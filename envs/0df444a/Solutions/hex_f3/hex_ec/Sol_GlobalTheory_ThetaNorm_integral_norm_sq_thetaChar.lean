-- Prove2me | solution 1 for GlobalTheory.ThetaNorm.integral_norm_sq_thetaChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:58.814628+00:00
-- url     : https://prove2.me/submissions/52c6464e-67e2-47d0-b1b0-84a23c6ae194

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_87.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UnfoldZn
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_12.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_NormSqRiemannThetaMulExpPeriodic
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Theorems.hex_48.hex_3b.Thm_GlobalTheory_ThetaNorm_lintegral_lintegral_norm_sq_riemannTheta
import Theorems.hex_4e.hex_3e.Thm_GlobalTheory_RiemannThetaModel_riemannTheta_eq_thetaChar
import Theorems.hex_64.hex_78.Thm_GlobalTheory_continuousOn_riemannTheta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix MeasureTheory
open scoped Real MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaNorm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.ThetaNorm
theorem _root_.solution :
    ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℝ), τ.IsSymm →
      (τ.map Complex.im).PosDef →
      ∫ p in Set.pi Set.univ (fun _ : Fin g ⊕ Fin g => Set.Ico (0 : ℝ) 1),
        ‖thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ))
            ((fun i => (p (.inl i) : ℂ)) + τ.mulVec (fun i => (p (.inr i) : ℂ)))‖ ^ 2 *
          Real.exp (-2 * Real.pi *
            ((fun i => p (.inr i)) ⬝ᵥ (τ.map Complex.im).mulVec (fun i => p (.inr i)))) =
        (Real.sqrt (2 ^ g * (τ.map Complex.im).det))⁻¹ := by
  intro g τ a b hs hp
  have h : IsSiegel τ := ⟨hs, hp⟩
  have hθ : Continuous (riemannTheta a b τ) :=
    (continuousOn_riemannTheta a b).comp_continuous (f := fun v => (v, τ)) (by fun_prop)
      fun v => ⟨trivial, h⟩
  simp only [← RiemannThetaModel.riemannTheta_eq_thetaChar]
  set f : (Fin g → ℝ) × (Fin g → ℝ) → ℝ := fun q =>
    ‖riemannTheta a b τ ((fun i => (q.1 i : ℂ)) + τ *ᵥ fun i => (q.2 i : ℂ))‖ ^ 2 *
      Real.exp (-2 * π * (q.2 ⬝ᵥ τ.map Complex.im *ᵥ q.2)) with hf
  have hfc : Continuous f := by
    refine Continuous.mul (((hθ.comp ?_).norm).pow 2) ?_
    · refine continuous_pi fun i => ?_
      simp only [Pi.add_apply, dotProduct, mulVec]
      fun_prop
    · simp only [dotProduct, mulVec]
      fun_prop
  have hmp := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin g ⊕ Fin g => ℝ)
  set C := Set.univ.pi fun _ : Fin g => Set.Ico (0 : ℝ) 1 with hC
  have hpre : Set.pi Set.univ (fun _ : Fin g ⊕ Fin g => Set.Ico (0 : ℝ) 1) =
      MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin g ⊕ Fin g => ℝ) ⁻¹' (C ×ˢ C) := by
    ext p
    simp [hC, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have key := hmp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) f (C ×ˢ C)
  rw [hpre]
  refine key.trans ?_
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun q => by
      simp only [hf]; positivity) hfc.aestronglyMeasurable, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm' (fun q => ENNReal.ofReal (f q))
      (ENNReal.measurable_ofReal.comp hfc.measurable)]
  simp only [hf, hC]
  rw [lintegral_lintegral_norm_sq_riemannTheta h, ENNReal.toReal_ofReal (by positivity)]
end GlobalTheory.ThetaNorm
