-- Prove2me | Theorems.hex_10.hex_96.Thm_GlobalTheory_EvenLatIwasawa_exists_move
-- name    : GlobalTheory.EvenLatIwasawa.exists_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:10.007928+00:00
-- url     : https://prove2.me/theorems/1096a36f-f474-4d5b-b286-b8db0c0312eb
-- title:
--   Even Lat Iwasawa: exists move
-- statement:
--   The Even Lat Iwasawa construction uses the exists move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L83-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L83-L100

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}

theorem GlobalTheory.EvenLatIwasawa.exists_move (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (hR : ∀ a ∈ R, σ a ∈ R)
    (hL : ∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) {x z : Fin n → A} (hx : x ∈ L) (hz : z ∈ L)
    (hxx : hform σ J x x = 0) (hzz : hform σ J z z = 0) {η d : A} (hη : η ∈ R) (hd : d ∈ R) (hηη : η * η = η)
    (hση : σ η = η) (h : η * hform σ J z x * d = η) :
    ∃ k ∈ UJ σ J ⊓ stabGL L, k.1 *ᵥ x = (1 - η) • x + η • z := by sorry
