-- Prove2me | Theorems.hex_11.hex_09.Thm_GlobalTheory_Harm_isHarmonic_of_mem_adjoin_formSet
-- name    : GlobalTheory.Harm.isHarmonic_of_mem_adjoin_formSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:02:36.948974+00:00
-- url     : https://prove2.me/theorems/11099455-265b-4959-9038-10d2e9e7b382
-- title:
--   Harm: is Harmonic of mem adjoin form Set
-- statement:
--   The Harm construction uses the is Harmonic of mem adjoin form Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L116-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L116-L130

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ] {ι ι' : Type*}

theorem GlobalTheory.Harm.isHarmonic_of_mem_adjoin_formSet {ε : T → ι → κ → R} {φ : T → ι' → κ → R}
    (h : ∀ t c d, ε t c ⬝ᵥ φ t d = 0) {P : Poly R T p q κ}
    (hP : P ∈ Algebra.adjoin R (formSet ε φ)) : IsHarmonic P := by sorry
