-- Prove2me | Theorems.hex_36.hex_d0.Thm_GlobalTheory_MaxEvenLat_hform_swap
-- name    : GlobalTheory.MaxEvenLat.hform_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:51:30.458315+00:00
-- url     : https://prove2.me/theorems/36d0c797-e1a7-4ca4-ac0f-73f5e3a409d3
-- title:
--   Max Even Lat: hform swap
-- statement:
--   The Max Even Lat construction uses the hform swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeAdelic.lean#L30-L37

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory GlobalTheory.MaxEvenLat
open Formalism.UG
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.MaxEvenLat.hform_swap (σ : A →+* A) (hσ : ∀ a, σ (σ a) = a) (J : Matrix (Fin n) (Fin n) A)
    (hJ : ∀ i j, σ (J j i) = J i j) (x y : Fin n → A) :
    hform σ J y x = σ (hform σ J x y) := by sorry
