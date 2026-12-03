-- Prove2me | Theorems.hex_48.hex_5a.Thm_P2M_GlobalTheory_MemLoc_FilLaws__D_alg_339d39d09da0
-- name    : P2M_GlobalTheory_MemLoc_FilLaws__D_alg_339d39d09da0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:12:50.342141+00:00
-- url     : https://prove2.me/theorems/485a189e-c6e2-5cd2-8765-2b9f77886735
-- title:
--   P2 M Global Theory Mem Loc Fil Laws  D alg 339d39d09da0: P2 M Global Theory Mem Loc Fil Laws  D alg 339d39d09da0
-- statement:
--   The P2 M Global Theory Mem Loc Fil Laws  D alg 339d39d09da0 construction uses the P2 M Global Theory Mem Loc Fil Laws  D alg 339d39d09da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L53-L56

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_b9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompatibleRootsOfUnityAndTiltPadicStatement
import Definitions.hex_ff.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KerThetaLocalizedEqSpanFontaineXiElementStatement
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_19.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsFieldStatement
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPowStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FilLaws
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_FilLaws__D_alg_339d39d09da0 (g : Per.Gq l) (y : Per.BdRp l) :
    Per.σD g (algebraMap (Per.BdRp l) (Per.BdR l) y) =
      algebraMap (Per.BdRp l) (Per.BdR l) (Per.σDp g y) := by sorry

alias «GlobalTheory».«MemLoc».«FilLaws».«σD_alg» := P2M_GlobalTheory_MemLoc_FilLaws__D_alg_339d39d09da0
