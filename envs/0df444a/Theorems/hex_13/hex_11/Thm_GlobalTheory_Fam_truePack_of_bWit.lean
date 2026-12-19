-- Prove2me | Theorems.hex_13.hex_11.Thm_GlobalTheory_Fam_truePack_of_bWit
-- name    : GlobalTheory.Fam.truePack_of_bWit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:02:41.164229+00:00
-- url     : https://prove2.me/theorems/13112165-8b03-5ced-8948-c90ff0c16c4f
-- title:
--   Fam: true Pack of b Wit
-- statement:
--   The Fam construction uses the true Pack of b Wit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TruePackOfBundle.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TruePackOfBundle.lean#L15-L26

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_d0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharactersMatchBundleStatement
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_fb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTopReadingBundleStatement
import Definitions.hex_a7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NatCastNotMemOfCoprime
import Definitions.hex_48.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TruePackOfBundle
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fam

theorem GlobalTheory.Fam.truePack_of_bWit : ∀ {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Bl.Prm hL} {K : Ctx} (q : Bl.WPt p.s K) {c : ℝ}
    (b : Bundle (q.w.D q.Z) q.O c), Bl.BWit q b → Nonempty (Bl.RXs q.x.what₂) → PtRows b → TruePack (packB b) := by sorry
