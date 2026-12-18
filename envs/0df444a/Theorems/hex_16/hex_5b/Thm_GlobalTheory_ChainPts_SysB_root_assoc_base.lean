-- Prove2me | Theorems.hex_16.hex_5b.Thm_GlobalTheory_ChainPts_SysB_root_assoc_base
-- name    : GlobalTheory.ChainPts.SysB.root_assoc_base
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:50:16.202579+00:00
-- url     : https://prove2.me/theorems/165b2307-be18-59f4-9701-959aa80fde20
-- title:
--   Sys B: root assoc base
-- statement:
--   The Sys B construction uses the root assoc base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L18-L30

import Mathlib
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActMatApply
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.CechPic
open GlobalTheory.GroupBplus (AffOp Kbar)
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.SysB
variable {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.ChainPts.SysB.root_assoc_base {ξ : R} (hz : IsPrimitiveRoot ξ p) : Associated ((ξ - 1) ^ (p - 1)) (p : R) := by sorry
