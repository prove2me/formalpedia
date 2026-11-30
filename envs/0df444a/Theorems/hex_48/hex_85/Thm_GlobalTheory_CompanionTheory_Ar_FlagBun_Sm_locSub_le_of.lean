-- Prove2me | Theorems.hex_48.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_locSub_le_of
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.locSub_le_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:33:01.910972+00:00
-- url     : https://prove2.me/theorems/48857c6b-25dc-5907-9542-7783dcaa9616
-- title:
--   Sm: loc Sub le of
-- statement:
--   The Sm construction uses the loc Sub le of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartFrameMatrixRegular.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartFrameMatrixRegular.lean#L26-L28

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_cc.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartFrameMatrixRegular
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
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.locSub_le_of {F : Type} [Field F] {R T : Subring F} {a : F} (h : R ≤ T) (ha : a⁻¹ ∈ T) :
    locSub R a ≤ T := by sorry
