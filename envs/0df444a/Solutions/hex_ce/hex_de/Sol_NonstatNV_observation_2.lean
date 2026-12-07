-- Prove2me | solution 1 for NonstatNV.observation_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:07:41.74765+00:00
-- url     : https://prove2.me/submissions/44903c10-38e4-404d-92f9-39eb0ca883b4

import Definitions.hex_55.hex_24.Def_NonstatNV_Model_Standing
import Definitions.hex_6c.hex_e6.Def_NonstatNV_Model_LipschitzCost
import Definitions.hex_ba.hex_b1.Def_NonstatNV_Model_IsInstance
import Definitions.hex_47.hex_19.Def_NonstatNV_Model_IsPolicy
import Definitions.hex_69.hex_ee.Def_NonstatNV_Model_intervalRegret

open MeasureTheory

namespace NonstatNV.Obs2

lemma cost_nonneg (M : Model) {μ b h q : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    0 ≤ M.cost μ b h q :=
  integral_nonneg fun d => by positivity

lemma cost_le_at_min (M : Model) (hM : M.Standing) {b h q : ℝ} (hb : b ∈ Set.Icc 0 M.bmax)
    (hh : h ∈ Set.Icc 0 M.hmax) (hq : q ∈ M.Q) :
    M.cost M.μmin b h q ≤ M.bmax * ∫ d, |d| ∂(M.D M.μmin : Measure ℝ) +
      M.hmax * (M.Qmax + ∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) := by
  obtain ⟨hmm, -, -, -, hQ, hD⟩ := hM
  have hint := (hD M.μmin ⟨le_rfl, hmm⟩).1
  have hq' := hQ hq
  have habs : Integrable (fun d : ℝ => |d|) (M.D M.μmin : Measure ℝ) := hint.abs
  have hg : Integrable (fun d : ℝ => M.bmax * |d| + M.hmax * (M.Qmax + |d|))
      (M.D M.μmin : Measure ℝ) :=
    (habs.const_mul _).add ((integrable_const _).add habs |>.const_mul _)
  have key : M.cost M.μmin b h q ≤
      ∫ d, (M.bmax * |d| + M.hmax * (M.Qmax + |d|)) ∂(M.D M.μmin : Measure ℝ) := by
    unfold Model.cost
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun d => ?_) hg
      (Filter.Eventually.of_forall fun d => ?_)
    · have := hb.1; have := hh.1; positivity
    · have h1 : max (d - q) 0 ≤ |d| := max_le (by linarith [le_abs_self d, hq'.1]) (abs_nonneg d)
      have h2 : max (q - d) 0 ≤ M.Qmax + |d| :=
        max_le (by linarith [neg_abs_le d, hq'.2]) (by linarith [abs_nonneg d, hq'.1, hq'.2])
      have h3 : 0 ≤ max (d - q) 0 := le_max_right _ _
      have h4 : 0 ≤ max (q - d) 0 := le_max_right _ _
      calc b * max (d - q) 0 + h * max (q - d) 0
          ≤ M.bmax * max (d - q) 0 + M.hmax * max (q - d) 0 := by
            gcongr
            · exact hb.2
            · exact hh.2
        _ ≤ M.bmax * |d| + M.hmax * (M.Qmax + |d|) := by
            gcongr
            · linarith [hb.1, hb.2]
            · linarith [hh.1, hh.2]
  have hc : Integrable (fun d : ℝ => M.Qmax + |d|) (M.D M.μmin : Measure ℝ) :=
    (integrable_const _).add habs
  rw [integral_add (habs.const_mul _) (hc.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) habs] at key
  simpa using key

end NonstatNV.Obs2

open NonstatNV in
theorem solution (M : Model) (ℓ : ℝ) (hM : M.Standing) (hℓ : M.LipschitzCost ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (q : ℕ → (ℕ → ℝ) → ℝ), M.IsPolicy T q →
      ∀ μ b h : ℕ → ℝ, M.IsInstance T μ b h →
      ∀ lo hi : ℕ, 1 ≤ lo → lo ≤ hi → hi ≤ T →
        M.intervalRegret μ b h q lo hi ≤ C * ((hi : ℝ) - lo + 1) := by
  set C₀ := M.bmax * ∫ d, |d| ∂(M.D M.μmin : Measure ℝ) +
      M.hmax * (M.Qmax + ∫ d, |d| ∂(M.D M.μmin : Measure ℝ)) + ℓ * (M.μmax - M.μmin)
  refine ⟨|C₀| + 1, by positivity, ?_⟩
  intro T q hq μ b h hinst lo hi hlo hlohi hhiT
  obtain ⟨hmm, -, -, hQne, -, -⟩ := id hM
  -- each term of the sum lies in `[0, C₀]`
  have term : ∀ t ∈ Finset.Icc lo hi, ∀ ω : ℕ → ℝ,
      0 ≤ M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t) ∧
      M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t) ≤ |C₀| + 1 := by
    intro t ht ω
    have ht' : t ∈ Finset.Icc 1 T := by
      simp only [Finset.mem_Icc] at ht ⊢; omega
    obtain ⟨hμ, hb, hh⟩ := hinst t ht'
    have hqQ : q t ω ∈ M.Q := (hq t ht').2.1 ω
    have hbdd : BddBelow (Set.range fun q' : M.Q => M.cost (μ t) (b t) (h t) q') :=
      ⟨0, by rintro _ ⟨q', rfl⟩; exact Obs2.cost_nonneg M hb.1 hh.1⟩
    have hopt_le : M.opt (μ t) (b t) (h t) ≤ M.cost (μ t) (b t) (h t) (q t ω) :=
      ciInf_le hbdd (⟨q t ω, hqQ⟩ : M.Q)
    have hopt_nn : 0 ≤ M.opt (μ t) (b t) (h t) := by
      have : Nonempty M.Q := hQne.to_subtype
      exact le_ciInf fun q' => Obs2.cost_nonneg M hb.1 hh.1
    refine ⟨by linarith, ?_⟩
    have hlip := hℓ.2 (b t) hb (h t) hh (q t ω) hqQ (μ t) hμ M.μmin ⟨le_rfl, hmm⟩
    have hmin := Obs2.cost_le_at_min M hM hb hh hqQ
    have habs : |μ t - M.μmin| ≤ M.μmax - M.μmin := by
      rw [abs_of_nonneg (by linarith [hμ.1])]; linarith [hμ.2]
    have h1 := (abs_le.mp hlip).2
    have h2 : ℓ * |μ t - M.μmin| ≤ ℓ * (M.μmax - M.μmin) :=
      mul_le_mul_of_nonneg_left habs hℓ.1
    linarith [le_abs_self C₀]
  unfold Model.intervalRegret
  have hbound : ∀ ω, ‖∑ t ∈ Finset.Icc lo hi,
      (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t))‖ ≤
        (|C₀| + 1) * ((hi : ℝ) - lo + 1) := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun t ht => (term t ht ω).1)]
    calc _ ≤ ∑ t ∈ Finset.Icc lo hi, (|C₀| + 1) := Finset.sum_le_sum fun t ht => (term t ht ω).2
      _ = (|C₀| + 1) * ((hi : ℝ) - lo + 1) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
        congr 1
        rw [Nat.cast_sub (by omega)]; push_cast; ring
  have : IsProbabilityMeasure (M.demandLaw μ) := by
    unfold Model.demandLaw; infer_instance
  calc _ ≤ ‖∫ ω, ∑ t ∈ Finset.Icc lo hi,
        (M.cost (μ t) (b t) (h t) (q t ω) - M.opt (μ t) (b t) (h t)) ∂(M.demandLaw μ)‖ :=
        Real.le_norm_self _
    _ ≤ (|C₀| + 1) * ((hi : ℝ) - lo + 1) := by
        simpa using norm_integral_le_of_norm_le_const (μ := M.demandLaw μ)
          (Filter.Eventually.of_forall hbound)
