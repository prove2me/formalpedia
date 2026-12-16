-- Prove2me | Theorems.hex_32.hex_8d.Thm_GlobalTheory_AtMember_conj_gen_mem_frame
-- name    : GlobalTheory.AtMember.conj_gen_mem_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:32:15.501739+00:00
-- url     : https://prove2.me/theorems/328d2290-23e2-5972-8da9-6a4fae904403
-- title:
--   At Member: conj gen mem frame
-- statement:
--   The At Member construction uses the conj gen mem frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjGeneratorsMemFramePrimesTrueColumns.lean#L11-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjGeneratorsMemFramePrimesTrueColumns.lean#L11-L83

import Definitions.hex_d3.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldTies
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LargeFor
import Definitions.hex_8a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjGeneratorsMemFramePrimesTrueColumns
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_1f.hex_dd.Thm_GlobalTheory_MemLoc_TateTwist_full

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.AtMember
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AtMember
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.AtMember.conj_gen_mem_frame : ∀ (B : Base) (f : Fr B.toPre) (T : TwDat B) (w : Bl.ColW B f T) (Z : w.Lt) (t : Bl.ColT w Z), HalfAt (Formalism.L2.Herm.toErrXS t.full.1) (Fr.at (w.st Z) f) := by sorry
