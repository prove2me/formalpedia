-- Prove2me | solution 1 for FuchsThesis.Coding.eq_2_141_2_142
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T21:56:01.808585+00:00
-- url     : https://prove2.me/submissions/432a53d9-9bec-4404-86d2-1a3bb38f40c9

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_dc.hex_b3.Def_FuchsThesis_Coding_IsInstantaneous
import Definitions.hex_40.hex_07.Def_FuchsThesis_Coding_expLength
import Definitions.hex_6e.hex_ae.Def_FuchsThesis_Coding_minLength
import Definitions.hex_13.hex_10.Def_BBPSSW_Distill_shannonBits
import Theorems.hex_63.hex_50.Thm_FuchsThesis_Coding_lemma_2_3_existence

namespace FuchsThesis.Coding
open scoped BigOperators
private theorem p2m_shannon_cost {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp1 : ∑ i, p i = 1) :
    (∑ i, p i * (-Real.logb 2 (p i) + 1)) = BBPSSW.Distill.shannonBits p + 1 := by
  simp only [mul_add, mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    BBPSSW.Distill.shannonBits, hp1]

private theorem p2m_shannon_min_le {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (c : ι → List Bool) (hc : IsInstantaneous c) :
    minLength p ≤ expLength p c := by
  unfold minLength
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨d, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp0 i) (by positivity))
  · exact ⟨c, hc, rfl⟩

private theorem p2m_shannon_kraft {x : ℝ} (hx : 0 < x) (k : ℤ)
    (hk : -Real.logb 2 x ≤ (k : ℝ)) : (2 : ℝ) ^ (-k) ≤ x := by
  rw [← Real.rpow_intCast, Int.cast_neg, ← Real.rpow_logb (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) ≠ 1) hx]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
end FuchsThesis.Coding
open scoped BigOperators
namespace FuchsThesis.Coding

/-- Fuchs, *Distinguishability and Accessible Information in Quantum Theory*,
arXiv:quant-ph/9601020v1, eqs. (2.141)–(2.142), p.39 (PDF p.48): "there is an instantaneous code
with codeword lengths given by `l(xᵢ) = ⌈−log p(xᵢ)⌉` (2.141) … because these integers satisfy the
Kraft inequality. Therefore it must hold that
`l̄_min ≤ ∑ᵢ p(xᵢ)⌈−log p(xᵢ)⌉ ≤ ∑ᵢ p(xᵢ)(−log p(xᵢ) + 1) = H(p) + 1` (2.142)."

**Formalization Note.** Messages form an arbitrary finite type `ι`; `log` is `Real.logb 2` and
`⌈·⌉` is `Int.ceil`. The hypothesis `hpos : ∀ i, 0 < p i` excludes exactly the messages for which
`⌈−log p(xᵢ)⌉` in (2.141) is undefined (`p(xᵢ) = 0`); the theorem `theorem_2_8` itself allows
zero probabilities. The conclusion has four parts: the code of (2.141) exists, and the two
inequalities and the final equality of the chain (2.142), with `H(p)` the published
`BBPSSW.Distill.shannonBits p = −∑ᵢ pᵢ log₂ pᵢ`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hpos : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    (∃ c : ι → List Bool, IsInstantaneous c ∧
        ∀ i, ((c i).length : ℤ) = ⌈-Real.logb 2 (p i)⌉) ∧
      minLength p ≤ ∑ i, p i * (⌈-Real.logb 2 (p i)⌉ : ℝ) ∧
      ∑ i, p i * (⌈-Real.logb 2 (p i)⌉ : ℝ) ≤ ∑ i, p i * (-Real.logb 2 (p i) + 1) ∧
      ∑ i, p i * (-Real.logb 2 (p i) + 1) = BBPSSW.Distill.shannonBits p + 1 := by
  classical
  let k (i : ι) : ℤ := ⌈-Real.logb 2 (p i)⌉
  have hK : ∑ i, (2 : ℝ) ^ (-(k i)) ≤ 1 := by
    rw [← hp1]
    exact Finset.sum_le_sum fun i _ =>
      p2m_shannon_kraft (hpos i) (k i) (Int.le_ceil _)
  obtain ⟨c, hc, hlen⟩ := lemma_2_3_existence k hK
  refine ⟨⟨c, hc, hlen⟩, ?_, ?_, p2m_shannon_cost p hp1⟩
  · have he : expLength p c = ∑ i, p i * (k i : ℝ) := by
      unfold expLength
      apply Finset.sum_congr rfl
      intro i _
      rw [← hlen i]
      simp
    simpa only [he] using p2m_shannon_min_le p (fun i => (hpos i).le) c hc
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Int.ceil_lt_add_one _).le (hpos i).le


end FuchsThesis.Coding

