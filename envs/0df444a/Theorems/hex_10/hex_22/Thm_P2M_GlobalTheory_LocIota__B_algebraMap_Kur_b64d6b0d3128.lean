-- Prove2me | Theorems.hex_10.hex_22.Thm_P2M_GlobalTheory_LocIota__B_algebraMap_Kur_b64d6b0d3128
-- name    : P2M_GlobalTheory_LocIota__B_algebraMap_Kur_b64d6b0d3128
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:12:11.417126+00:00
-- url     : https://prove2.me/theorems/1022a1f1-aba6-4685-9d85-fff2a11a90a7
-- title:
--   P2 M Global Theory Loc Iota  B algebra Map Kur b64d6b0d3128: P2 M Global Theory Loc Iota  B algebra Map Kur b64d6b0d3128
-- statement:
--   The P2 M Global Theory Loc Iota  B algebra Map Kur b64d6b0d3128 construction uses the P2 M Global Theory Loc Iota  B algebra Map Kur b64d6b0d3128 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisExtra.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisExtra.lean#L9-L18

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_5b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisExtra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open GlobalTheory GlobalTheory.LocIota

theorem P2M_GlobalTheory_LocIota__B_algebraMap_Kur_b64d6b0d3128 {l : ℕ} [Fact l.Prime] (P : LocPrime l) (c : ↥(MaximalUnramifiedExtension l)) :
    P.ιB (algebraMap ↥(MaximalUnramifiedExtension l) P.R.B c) = algebraMap (Om l) P.R.BdR (c : Om l) := by sorry

alias «GlobalTheory».«LocIota».«ιB_algebraMap_Kur» := P2M_GlobalTheory_LocIota__B_algebraMap_Kur_b64d6b0d3128
