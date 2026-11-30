-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx4.regularity_at_place_of_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:56:38.921598+00:00
-- url     : https://prove2.me/submissions/512cf653-ba49-4fc8-827f-cca37df319ce

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Theorems.hex_66.hex_39.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_nonneg
import Theorems.hex_06.hex_0b.Thm_Formalism_FourierDecayAlt_P_TBBx4_pt_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx4
open MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB
open scoped ENNReal ComplexConjugate
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
namespace Formalism.FourierDecayAlt.P.TBBx4
theorem _root_.solution (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (b C₃ : ℝ) (a₁ : ℕ)
    (hb : 0 ≤ b)
    (hexp : ∀ a, a ≤ a₁ → ∃ (n : ℕ) (fi : Fin n → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (co : Fin n → ℂ),
      ∑ i, ‖co i‖ ≤ b ^ (C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * (a : ℝ)) ∧
      (∀ i, jN2 p (fi i) ≤ jN2 p f) ∧
      (∀ i, AEMeasurable fun c : Fin (P.r + 1) → ℂ =>
        ENNReal.ofReal (Ew p (fun _ => 1) (fi i) (P.r + 1) [] (bigPt P.r c))) ∧
      ∀ c : Fin (P.r + 1) → ℂ, D.IsLocPt (bigPt P.r c) (P.r + 1) → 0 < Gp p (bigPt P.r c) →
        ((D.ptMatN (bigPt P.r c) (P.r + 1)).det ^ a) • p.V f (bigPt P.r c) =
          ∑ i, co i • p.V (fi i) (bigPt P.r c)) :
    RegularityBoundBigCell p f b C₃ a₁ := by
  intro a ha
  obtain ⟨n, fi, co, hsum, hj, hmeas, hE⟩ := hexp a ha
  set S := ∑ i, ‖co i‖ with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  set B₀ := b ^ (C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * (a : ℝ))
  have hB₀ : b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * (a : ℝ)) = B₀ ^ 2 := by
    rw [show 2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * (a : ℝ) = C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * (a : ℝ) * 2 by ring,
      Real.rpow_mul hb, Real.rpow_two]
  have hpt : ∀ c : Fin (P.r + 1) → ℂ,
      ENNReal.ofReal (‖(D.ptMatN (bigPt P.r c) (P.r + 1)).det‖ ^ (2 * a) *
        Ew p (fun _ => 1) f (P.r + 1) [] (bigPt P.r c)) ≤
      ENNReal.ofReal S * ∑ i, ENNReal.ofReal ‖co i‖ *
        ENNReal.ofReal (Ew p (fun _ => 1) (fi i) (P.r + 1) [] (bigPt P.r c)) := by
    intro c
    refine (ENNReal.ofReal_le_ofReal (pt_bound p f fi co a _ (hE c))).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hS, ENNReal.ofReal_sum_of_nonneg
      (fun i _ => mul_nonneg (norm_nonneg _) (ew_nonneg p _ _))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (norm_nonneg _)
  unfold bigCellDetWeightedEnergyIntegral
  calc ∫⁻ c, ENNReal.ofReal (‖(D.ptMatN (bigPt P.r c) (P.r + 1)).det‖ ^ (2 * a) *
          Ew p (fun _ => 1) f (P.r + 1) [] (bigPt P.r c))
      ≤ ∫⁻ c, ENNReal.ofReal S * ∑ i, ENNReal.ofReal ‖co i‖ *
          ENNReal.ofReal (Ew p (fun _ => 1) (fi i) (P.r + 1) [] (bigPt P.r c)) := lintegral_mono hpt
    _ = ENNReal.ofReal S * ∑ i, ENNReal.ofReal ‖co i‖ * jN2 p (fi i) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum' _ fun i _ => (hmeas i).const_mul _]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ ENNReal.ofReal S * ∑ i, ENNReal.ofReal ‖co i‖ * jN2 p f := by
        gcongr with i
        exact hj i
    _ = ENNReal.ofReal (S * S) * jN2 p f := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _), ← mul_assoc,
          ← ENNReal.ofReal_mul hS]
    _ ≤ ENNReal.ofReal (b ^ (2 * C₃ * ((2 * P.r + 2 : ℕ) : ℝ) ^ 2 * (a : ℝ))) * jN2 p f := by
        rw [hB₀]
        gcongr
        rw [sq]
        exact mul_le_mul hsum hsum hS (hS.trans hsum)
end Formalism.FourierDecayAlt.P.TBBx4
