-- Prove2me | Theorems.hex_1a.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_power_step
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.power_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:37.475499+00:00
-- url     : https://prove2.me/theorems/1a40700e-9974-4ee9-b7d0-34335bdf0b7d
-- title:
--   Twist: power step
-- statement:
--   The Twist construction uses the power step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L434-L441
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L434-L441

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.power_step {R : Subring Ω} {A s g : Ω} (hA : A ∈ R) (hs0 : s ≠ 0) (hs : s⁻¹ ∈ R) {N M : ℕ} (hNM : N ≤ M)
    (hm : (A * s) ^ N * g ∈ R) : A ^ M * g ∈ R := by sorry
