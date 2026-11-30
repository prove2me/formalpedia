-- Prove2me | Theorems.hex_1e.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_frame_coords
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.frame_coords
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:33.742807+00:00
-- url     : https://prove2.me/theorems/1edbcbb7-38a5-4d30-a150-25de9b225275
-- title:
--   Twist: frame coords
-- statement:
--   The Twist construction uses the frame coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L360-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L360-L389

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.frame_coords {L : Lat ξ E} {r : ℕ} {b : Fin r → E} {q : Cpt ξ} (hb : L.IsFrameAt b q)
    {β : Fin r → Module.Dual Ω E} (hβ : ∀ k l, β k (b l) = if k = l then 1 else 0) {e : E} (he : e ∈ L q) :
    (∀ k, β k e ∈ regAt ξ q) ∧ e = ∑ k, β k e • b k := by sorry
