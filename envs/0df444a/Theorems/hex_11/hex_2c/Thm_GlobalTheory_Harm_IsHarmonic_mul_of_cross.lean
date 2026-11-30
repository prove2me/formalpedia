-- Prove2me | Theorems.hex_11.hex_2c.Thm_GlobalTheory_Harm_IsHarmonic_mul_of_cross
-- name    : GlobalTheory.Harm.IsHarmonic.mul_of_cross
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:12:19.917944+00:00
-- url     : https://prove2.me/theorems/112c8601-b922-5a0c-a941-4ebf1c737dbb
-- title:
--   Is Harmonic: mul of cross
-- statement:
--   The Is Harmonic construction uses the mul of cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsHarmonicProdOfDisjointColumns.lean#L48-L51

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
variable [Fintype κ]

theorem GlobalTheory.Harm.IsHarmonic.mul_of_cross {P Q : Poly R T p q κ} (hP : IsHarmonic P) (hQ : IsHarmonic Q)
    (h : ∀ t a b, cross t a b P Q = 0) (h' : ∀ t a b, cross t a b Q P = 0) :
    IsHarmonic (P * Q) := by sorry
