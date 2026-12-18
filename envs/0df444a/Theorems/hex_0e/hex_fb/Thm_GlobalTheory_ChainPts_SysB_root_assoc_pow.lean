-- Prove2me | Theorems.hex_0e.hex_fb.Thm_GlobalTheory_ChainPts_SysB_root_assoc_pow
-- name    : GlobalTheory.ChainPts.SysB.root_assoc_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:50:49.455747+00:00
-- url     : https://prove2.me/theorems/0efbce28-14d6-5433-a9e5-ca22dfd6ae3e
-- title:
--   Sys B: root assoc pow
-- statement:
--   The Sys B construction uses the root assoc pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L51-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalRoots.lean#L51-L59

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

theorem GlobalTheory.ChainPts.SysB.root_assoc_pow (j : ℕ) : ∀ {ξ : R}, IsPrimitiveRoot ξ (p ^ (j + 1)) →
    Associated ((ξ - 1) ^ (p ^ j * (p - 1))) (p : R) := by sorry
