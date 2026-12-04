-- Prove2me | Theorems.hex_3e.hex_14.Thm_GlobalTheory_WindowIso_isNil_lift
-- name    : GlobalTheory.WindowIso.isNil_lift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:29.878614+00:00
-- url     : https://prove2.me/theorems/3e140761-afe0-57dc-a793-fd74bd3f00bb
-- title:
--   Window Iso: is Nil lift
-- statement:
--   The Window Iso construction uses the is Nil lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L96-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoWindowsOfMatrixCongrModTau.lean#L96-L124

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfFrobeniusSemilinearEquationExistsUniqueStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoWindowsOfMatrixCongrModTau
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.WindowIso

theorem GlobalTheory.WindowIso.isNil_lift {A B O ι : Type} [CommRing A] [CommRing B] [CommRing O] [Fintype ι]
    (θB : B →+* O) (σB : B →+* B) (θA : A →+* O) (φ : A →+* A) (a : A →+* B) (I : Ideal B)
    (hθ : ∀ x, θB (a x) = θA x) (hσ : ∀ x, σB (a x) = a (φ x)) (hI : ∀ x ∈ I, θB x = 0)
    (hσI : ∀ x ∈ I, σB x ∈ I) (K : Matrix ι ι B) (KA : Matrix ι ι A)
    (hK : ∀ i j, K i j - a (KA i j) ∈ I) (h : IsNil θB σB K) : IsNil θA φ KA := by sorry
