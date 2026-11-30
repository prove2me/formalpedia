-- Prove2me | Theorems.hex_19.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_le_locSub
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.le_locSub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:17:03.009331+00:00
-- url     : https://prove2.me/theorems/19db778c-b16e-4a37-add2-2fec779e1602
-- title:
--   Sm: le loc Sub
-- statement:
--   The Sm construction uses the le loc Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdUpdateDiv.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdUpdateDiv.lean#L13-L14

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
open AlgebraicGeometry CategoryTheory

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.le_locSub {F : Type} [Field F] (R : Subring F) (a : F) : R ≤ locSub R a := by sorry
