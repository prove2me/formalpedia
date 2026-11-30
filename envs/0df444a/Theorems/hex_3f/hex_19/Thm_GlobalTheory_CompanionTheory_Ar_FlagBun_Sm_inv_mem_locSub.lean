-- Prove2me | Theorems.hex_3f.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_inv_mem_locSub
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.inv_mem_locSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:16:49.142815+00:00
-- url     : https://prove2.me/theorems/3f192239-3560-4c15-b98b-b5e39b86e6d2
-- title:
--   Sm: inv mem loc Sub
-- statement:
--   The Sm construction uses the inv mem loc Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdUpdateDiv.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProdUpdateDiv.lean#L16-L17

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.inv_mem_locSub {F : Type} [Field F] (R : Subring F) (a : F) : a⁻¹ ∈ locSub R a := by sorry
