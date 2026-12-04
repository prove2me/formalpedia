-- Prove2me | Theorems.hex_3f.hex_67.Thm_P2M_GlobalTheory_Mem_Top_grpEquiv_apply__f04332d159c6
-- name    : P2M_GlobalTheory_Mem_Top_grpEquiv_apply__f04332d159c6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:28:26.986174+00:00
-- url     : https://prove2.me/theorems/3f676976-a52c-5aca-804a-39d1ea8ded84
-- title:
--   P2 M Global Theory Mem Top grp Equiv apply  f04332d159c6: P2 M Global Theory Mem Top grp Equiv apply  f04332d159c6
-- statement:
--   The P2 M Global Theory Mem Top grp Equiv apply  f04332d159c6 construction uses the P2 M Global Theory Mem Top grp Equiv apply  f04332d159c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TypeIdempotentCoeffAcrossLayers.lean#L63-L65

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaOfOfIsCharLab
import Definitions.hex_80.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowsRest
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedDataCharacter
import Definitions.hex_93.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentThetaData
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_42.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPreHasLetters
import Definitions.hex_3d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZOfCoeffMem
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top
open Formalism.BasicNotions Formalism.L2.Host GlobalTheory.Mem GlobalTheory.MemN GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.Mem.TypePl NumberField IsDedekindDomain Polynomial
variable {R : Ranks} {H : Host R}
attribute [local instance] GlobalTheory.Mem.Top.factType
variable {what₂ rows' : Rows.Data R} {N : NData R H what₂} {N' : NData R H rows'}

theorem P2M_GlobalTheory_Mem_Top_grpEquiv_apply__f04332d159c6 (A : NAut N) (A' : NAut N') (g : G0g N) (k : Fin 2) (v : N.PlG k) :
    grpEquiv A A' g ⟨k, plEquiv A A' k v⟩ = g ⟨k, v⟩ := by sorry

alias «GlobalTheory».«Mem».«Top».«grpEquiv_apply'» := P2M_GlobalTheory_Mem_Top_grpEquiv_apply__f04332d159c6
