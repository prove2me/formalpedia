-- Prove2me | Theorems.hex_32.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_frame_cover
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.frame_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:21.7014+00:00
-- url     : https://prove2.me/theorems/322cc4bd-c66b-4037-8576-04ef3a675d0d
-- title:
--   Twist: frame cover
-- statement:
--   The Twist construction uses the frame cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L214-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L214-L238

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.frame_cover (h : CoordTie ℤ ξ x) {L : Lat ξ E} {r : ℕ} {V : Submodule Ω E} (hL : L.IsVB r V)
    {c : κ} (hc : x c ≠ 0) :
    ∃ S : Finset (chartR x c), (∀ q : Cpt ξ, InChart ξ x c q → ∃ s ∈ S, unitAt ξ q (s : Ω)) ∧
      ∀ s ∈ S, ∃ b : Fin r → E, LinearIndependent Ω b ∧
        ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q (s : Ω) → L.IsFrameAt b q := by sorry
