-- Prove2me | solution 1 for GlobalTheory.TorsionModel.exists_ell_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:24.805965+00:00
-- url     : https://prove2.me/submissions/e95b6edd-18cc-4000-af70-594cee98764f

import Mathlib
import Definitions.hex_d2.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPureBCId
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_11.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffCurveOver
import Definitions.hex_02.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmEllipticCurveIntegersWithPeriod
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EllPullExistsOAct
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtDvrOfCardTorsion
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_6e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmEllipticCurveGaloisTorsionSections
import Theorems.hex_f2.hex_29.Thm_GlobalTheory_CM_EllExists_exists_ell
import Theorems.hex_86.hex_d1.Thm_GlobalTheory_CM_homExtDvr_of_card_torsion
import Theorems.hex_ce.hex_c1.Thm_GlobalTheory_PureType_exists_isThetaUnif
import Theorems.hex_ae.hex_d9.Thm_GlobalTheory_UU_TorsionCount_card_torsion_points_unconditional
import Theorems.hex_88.hex_3e.Thm_GlobalTheory_cmCurve_closed
import Theorems.hex_00.hex_70.Thm_GlobalTheory_exists_isKroneckerChar
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PureLift
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.TorsionModel
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) :
    ∃ (M : IntermediateField ℚ ℂ) (_ : NumberField M) (ω : 𝓞 M) (C : GlobalTheory.CM.Ell H (𝓞 M) ω) (C₀ : GlobalTheory.CompRat.Curve H)
      (ψ : C₀.P.A.left ⟶ C.P.A.left), (2 * ω - 1) ^ 2 = -(H.d : 𝓞 M) ∧
      IsGrpPullback C₀.P.A C.P.A (spMap ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M))) ψ := by
  have : NeZero H.d := ⟨H.d_prime.ne_zero⟩
  obtain ⟨χ, hχ⟩ := exists_isKroneckerChar (d := H.d) H.d_prime.ne_zero (Or.inr (by have := H.d_mod; omega))
  obtain ⟨M, _, ω, C, -, hω, hC, -⟩ := CM.EllExists.exists_ell cmCurve_closed thetaUnifAV_all firstFiveLaws.1
    (CM.homExtDvr_of_card_torsion GlobalTheory.UU.TorsionCount.card_torsion_points_unconditional) E H χ hχ H.rt0 H.sqrt_neg_disc_sq
  obtain ⟨Q, ψ, hψ⟩ := exists_isPolFibre firstFiveLaws.1.polBaseChange
    ((algebraMap M ℂ).comp (algebraMap (𝓞 M) M)) C.P
  obtain ⟨u, hu⟩ := PureType.exists_isThetaUnif thetaUnifAV_all Q
  obtain ⟨c, hc, hΛ⟩ := hC Q ψ hψ u
  refine ⟨M, inferInstance, ω, C, ⟨Q, hψ.1.trans C.dim, u, hu, c, hc, hΛ⟩, ψ, ?_, hψ.2.1⟩
  refine RingOfIntegers.coe_injective ((algebraMap M ℂ).injective ?_)
  rw [← RingHom.comp_apply, ← RingHom.comp_apply]
  rw [map_pow, map_sub, map_mul, map_one, map_ofNat, map_neg, map_natCast, ← H.sqrt_neg_disc_sq, ← hω]
  rfl
