-- Prove2me | Theorems.hex_08.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Twist_twistGen_of_fintype
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.twistGen_of_fintype
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:32:59.441958+00:00
-- url     : https://prove2.me/theorems/0801f984-f814-4247-b6e7-72261cf26dad
-- title:
--   Twist: twist Gen of fintype
-- statement:
--   The Twist construction uses the twist Gen of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L422-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsTwistedGenerators.lean#L422-L432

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

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Twist.twistGen_of_fintype {T : Type} [Fintype T] {L : Lat ξ E} {m : ℕ} (φ : T → Module.Dual Ω E)
    (h1 : ∀ t (p : Cpt ξ) c, InChart ξ x c p → ∀ e ∈ L p, φ t e / x c ^ m ∈ regAt ξ p)
    (h2 : ∀ (p : Cpt ξ) c, InChart ξ x c p → ∀ w : Module.Dual Ω E, (∀ e ∈ L p, w e ∈ regAt ξ p) →
      ∃ g : T → Ω, (∀ t, g t ∈ regAt ξ p) ∧ ∀ e ∈ L p, w e = ∑ t, g t * (φ t e / x c ^ m)) :
    ∃ (n : ℕ) (φ' : Fin n → Module.Dual Ω E), IsTwistGen ξ x L m φ' := by sorry
