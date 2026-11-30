-- Prove2me | solution 1 for GlobalTheory.VacuumScalar.relIndex_eq_of_le_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:10:18.386618+00:00
-- url     : https://prove2.me/submissions/badf93a2-ebcb-442f-850a-9379efcefeab

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_41.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlacesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorConjHeisenbergMovedLatticeStatement
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeAgreeOfTrivialAtPrimeStatement
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_da.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddnessConditionHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.VacuumScalar
variable {G : Type} [AddCommGroup G]
namespace GlobalTheory.VacuumScalar
theorem _root_.solution {K C B : AddSubgroup G} (h1 : C ≤ B) (h2 : B ≤ C ⊔ (K ⊓ B)) :
    K.relIndex C = K.relIndex B := by
  have e : B = C ⊔ (K ⊓ B) := le_antisymm h2 (sup_le h1 inf_le_right)
  calc K.relIndex C = (K ⊓ C).relIndex C := (AddSubgroup.inf_relIndex_right _ _).symm
    _ = ((K ⊓ B) ⊓ C).relIndex C := by rw [inf_assoc, inf_eq_right.2 h1]
    _ = (K ⊓ B).relIndex C := AddSubgroup.inf_relIndex_right _ _
    _ = (K ⊓ B).relIndex (C ⊔ (K ⊓ B)) := (AddSubgroup.relIndex_sup_right _ _).symm
    _ = (K ⊓ B).relIndex B := by rw [← e]
    _ = K.relIndex B := AddSubgroup.inf_relIndex_right _ _
end GlobalTheory.VacuumScalar
