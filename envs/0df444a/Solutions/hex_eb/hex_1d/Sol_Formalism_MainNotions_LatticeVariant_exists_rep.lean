-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:08:21.226068+00:00
-- url     : https://prove2.me/submissions/8c4a2c7a-ccd2-49a3-a114-cd0432d16a44

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_7f.hex_d8.Thm_Formalism_MainNotions_LatticeVariant_exists_primitive_at
import Theorems.hex_d8.hex_3d.Thm_Formalism_MainNotions_LatticeVariant_exists_mul_integral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Polynomial Pointwise
variable {R F Ω : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution (F : Type) [Field F] [Algebra R F] [IsFractionRing R F] [Algebra F Ω] [IsScalarTower R F Ω]
    [Algebra.IsAlgebraic F Ω] (A : ValuationSubring Ω) (P : Ideal R) [P.IsPrime]
    (hP : ∀ r : R, A.valuation (algebraMap R Ω r) < 1 ↔ r ∈ P) {x : Ω} (hx : A.valuation x ≤ 1) :
    ∃ b s : integralClosure R Ω, ¬ A.valuation (s : Ω) < 1 ∧ (s : Ω) * x = b := by
  obtain ⟨g, hg, j, hj⟩ := exists_primitive_at F P x
  obtain ⟨s, hs, hi⟩ := exists_mul_integral A hx (g.map (algebraMap R (integralClosure R Ω))).natDegree
    (g.map (algebraMap R (integralClosure R Ω))) le_rfl (by rw [aeval_map_algebraMap]; exact hg)
    ⟨j, by
      rw [coeff_map]
      intro h
      exact hj ((hP _).1 h)⟩
  exact ⟨⟨_, hi⟩, s, hs, rfl⟩
end Formalism.MainNotions.LatticeVariant
