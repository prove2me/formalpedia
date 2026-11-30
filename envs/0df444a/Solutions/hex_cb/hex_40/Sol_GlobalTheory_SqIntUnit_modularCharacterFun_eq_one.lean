-- Prove2me | solution 1 for GlobalTheory.SqIntUnit.modularCharacterFun_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:59:34.600211+00:00
-- url     : https://prove2.me/submissions/f25a2e4b-594d-4ead-8667-b14abac4d69b

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlHomNnrealTrivialOfScalarTrivialStatement
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
import Theorems.hex_d4.hex_20.Thm_GlobalTheory_SqIntUnit_exists_ne_zero_ne_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d3.hex_9c.Thm_GlobalTheory_T_gl_hom_nnreal_trivial_of_scalar_trivial
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open MeasureTheory ComplexConjugate
open GlobalTheory GlobalTheory.SqIntUnit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
variable (k N)
namespace GlobalTheory.SqIntUnit
theorem _root_.solution (g : AdGL k N) : Measure.modularCharacterFun g = 1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  let φ : GL (Fin N) k →* NNReal :=
    Measure.modularCharacter.comp (QuotientGroup.mk' (Subgroup.center (GL (Fin N) k)))
  refine GlobalTheory.T.gl_hom_nnreal_trivial_of_scalar_trivial k (exists_ne_zero_ne_one k) N φ (fun z => ?_) g
  have hz : Matrix.GeneralLinearGroup.scalar (Fin N) z ∈ Subgroup.center (GL (Fin N) k) :=
    Subgroup.mem_center_iff.2 fun h => (Matrix.GeneralLinearGroup.scalar_commute z h).symm
  show Measure.modularCharacter (QuotientGroup.mk' _ _) = 1
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 hz, map_one]
end GlobalTheory.SqIntUnit
