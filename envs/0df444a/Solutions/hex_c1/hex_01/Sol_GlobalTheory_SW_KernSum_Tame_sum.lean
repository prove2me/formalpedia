-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.Tame.sum
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:52.408151+00:00
-- url     : https://prove2.me/submissions/2b47f1a9-b7c7-4ec7-91a1-00de50ead800

import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul

set_option autoImplicit false
open scoped BigOperators
open GlobalTheory.SW.KernSum

theorem solution {ι : Type} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h0 : Summable a) {κ : Type} (s : Finset κ) {x : κ → ι → ℝ}
    (hx : ∀ k, Tame a (x k)) : Tame a (fun i => ∑ k ∈ s, x k i) := by
  classical
  have hadd {f g : ι → ℝ} (hf : Tame a f) (hg : Tame a g) :
      Tame a (fun i => f i + g i) := by
    intro c hc
    have h2c : 0 ≤ 2 * c := mul_nonneg (by norm_num) hc
    apply Summable.of_nonneg_of_le
      (fun i => mul_nonneg (ha i) (Real.exp_pos _).le) _
      ((hf (2 * c) h2c).add (hg (2 * c) h2c))
    intro i
    rcases le_total (f i) (g i) with h | h
    · have he : c * (f i + g i) ≤ (2 * c) * g i := by
        nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]
      calc
        a i * Real.exp (c * (f i + g i)) ≤ a i * Real.exp ((2 * c) * g i) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (ha i)
        _ ≤ a i * Real.exp ((2 * c) * f i) + a i * Real.exp ((2 * c) * g i) :=
          le_add_of_nonneg_left (mul_nonneg (ha i) (Real.exp_pos _).le)
    · have he : c * (f i + g i) ≤ (2 * c) * f i := by
        nlinarith [mul_nonneg hc (sub_nonneg.mpr h)]
      calc
        a i * Real.exp (c * (f i + g i)) ≤ a i * Real.exp ((2 * c) * f i) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (ha i)
        _ ≤ a i * Real.exp ((2 * c) * f i) + a i * Real.exp ((2 * c) * g i) :=
          le_add_of_nonneg_right (mul_nonneg (ha i) (Real.exp_pos _).le)
  induction s using Finset.induction_on with
  | empty =>
      intro c hc
      simpa using h0
  | @insert k s hk ih =>
      simpa only [Finset.sum_insert hk] using hadd (hx k) ih
