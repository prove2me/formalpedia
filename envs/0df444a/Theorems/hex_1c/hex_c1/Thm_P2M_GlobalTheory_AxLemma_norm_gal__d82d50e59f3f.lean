-- Prove2me | Theorems.hex_1c.hex_c1.Thm_P2M_GlobalTheory_AxLemma_norm_gal__d82d50e59f3f
-- name    : P2M_GlobalTheory_AxLemma_norm_gal__d82d50e59f3f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:33:43.587658+00:00
-- url     : https://prove2.me/theorems/1cc1307f-d8f6-5849-9a86-8d32135e9518
-- title:
--   P2 M Global Theory Ax Lemma norm gal  d82d50e59f3f: P2 M Global Theory Ax Lemma norm gal  d82d50e59f3f
-- statement:
--   The P2 M Global Theory Ax Lemma norm gal  d82d50e59f3f construction uses the P2 M Global Theory Ax Lemma norm gal  d82d50e59f3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L47-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BoundedOrbitHasNearbyFixedPoint.lean#L47-L47

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_5f.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRootNormSubPowLe
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint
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
open Polynomial
open GlobalTheory GlobalTheory.AxLemma
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_AxLemma_norm_gal__d82d50e59f3f (g : GQ l) (x : Om l) : ‖g x‖ = ‖x‖ := by sorry

alias «GlobalTheory».«AxLemma».«norm_gal'» := P2M_GlobalTheory_AxLemma_norm_gal__d82d50e59f3f
