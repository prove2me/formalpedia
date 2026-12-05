-- Prove2me | Theorems.hex_34.hex_8c.Thm_GlobalTheory_WeightParamTie_infOf_neg_rev
-- name    : GlobalTheory.WeightParamTie.infOf_neg_rev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:52:36.010413+00:00
-- url     : https://prove2.me/theorems/348c489d-db8d-5d7b-8db7-e509023b0e6b
-- title:
--   Weight Param Tie: inf Of neg rev
-- statement:
--   The Weight Param Tie construction uses the inf Of neg rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightInfinitesimalCharacterParamOfLevelCompatib.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightInfinitesimalCharacterParamOfLevelCompatib.lean#L27-L40

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_77.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightHighestWeightExistsUniqueAntitoneStatement
import Definitions.hex_43.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgWeightContragredientExistsUnique
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighestWeightAtConjugateEmbeddingRevNegStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightInfinitesimalCharacterParamOfLevelCompatib
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
noncomputable section
open GlobalTheory GlobalTheory.WeightParamTie
open Formalism.L2

theorem GlobalTheory.WeightParamTie.infOf_neg_rev (n : ℕ) (lam : Fin n → ℤ) :
    NG.infOf (fun k => -lam (Fin.rev k)) = (NG.infOf lam).map Neg.neg := by sorry
