-- Prove2me | Theorems.hex_1f.hex_c3.Thm_GlobalTheory_GLSlice_blkGL_snd
-- name    : GlobalTheory.GLSlice.blkGL_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:47:40.149873+00:00
-- url     : https://prove2.me/theorems/1fc34eff-c7a1-53ff-883a-e62965049332
-- title:
--   GLSlice: blk GL snd
-- statement:
--   The GLSlice construction uses the blk GL snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransposeMulIncl.lean#L122-L134

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_19.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkEquivInl
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_1b.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeMulIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.GLSlice
variable {R S : Type} [CommRing R] [CommRing S] {a b : ℕ}
open GlobalTheory.LeviGA

theorem GlobalTheory.GLSlice.blkGL_snd {r : ℕ} (h : r ≤ a) (m : GL (Fin (a - r)) R) : blkGL h (1, m) = embGL (sndIx h) m := by sorry
