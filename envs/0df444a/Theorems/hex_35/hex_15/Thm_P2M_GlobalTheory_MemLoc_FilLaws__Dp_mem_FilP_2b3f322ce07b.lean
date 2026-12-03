-- Prove2me | Theorems.hex_35.hex_15.Thm_P2M_GlobalTheory_MemLoc_FilLaws__Dp_mem_FilP_2b3f322ce07b
-- name    : P2M_GlobalTheory_MemLoc_FilLaws__Dp_mem_FilP_2b3f322ce07b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:33:25.236469+00:00
-- url     : https://prove2.me/theorems/35150fc4-e56f-5aff-b9c7-2adb76594591
-- title:
--   P2 M Global Theory Mem Loc Fil Laws  Dp mem Fil P 2b3f322ce07b: P2 M Global Theory Mem Loc Fil Laws  Dp mem Fil P 2b3f322ce07b
-- statement:
--   The P2 M Global Theory Mem Loc Fil Laws  Dp mem Fil P 2b3f322ce07b construction uses the P2 M Global Theory Mem Loc Fil Laws  Dp mem Fil P 2b3f322ce07b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L58-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BdRFiltrationLaws.lean#L58-L74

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

theorem P2M_GlobalTheory_MemLoc_FilLaws__Dp_mem_FilP_2b3f322ce07b (g : Per.Gq l) (n : ℕ) (y : Per.BdRp l) (hy : y ∈ Per.FilP l n) :
    Per.σDp g y ∈ Per.FilP l n := by sorry

alias «GlobalTheory».«MemLoc».«FilLaws».«σDp_mem_FilP» := P2M_GlobalTheory_MemLoc_FilLaws__Dp_mem_FilP_2b3f322ce07b
