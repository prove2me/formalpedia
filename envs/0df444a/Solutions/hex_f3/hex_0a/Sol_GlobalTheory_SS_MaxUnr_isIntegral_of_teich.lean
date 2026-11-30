-- Prove2me | solution 1 for GlobalTheory.SS.MaxUnr.isIntegral_of_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:35:19.074896+00:00
-- url     : https://prove2.me/submissions/c1654402-f1e1-4c87-9a5b-93bb8b440dff

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_6b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteEtaleLocalSurjectiveOfIsSeparable
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAlgebrasOverHenselianAndComplete
import Definitions.hex_0f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompositumFiniteNormalIsPGroup
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KummerTwistRelationAndFixedField
import Definitions.hex_67.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArithFrobeniusAbsGalois
import Definitions.hex_9e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GaloisOfPrimePowerDegree
import Definitions.hex_5e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMaxUnramifiedFrobeniusTame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.MaxUnr
open IsLocalRing Polynomial
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace GlobalTheory.SS.MaxUnr
theorem _root_.solution {q : ℕ} (hq : 1 < q) {S : Type*} [CommRing S] [Algebra V S] {t : S}
    (ht : t ∈ Teich q S) : IsIntegral V t := by
  obtain ⟨f, hf, h⟩ := ht
  refine ⟨X ^ q ^ f - X, monic_X_pow_sub ?_, by simp [h]⟩
  refine lt_of_le_of_lt degree_X_le ?_
  exact_mod_cast Nat.one_lt_pow (by omega) hq
end GlobalTheory.SS.MaxUnr
