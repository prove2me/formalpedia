-- Prove2me | Theorems.hex_2a.hex_eb.Thm_GlobalTheory_Katz_SmallDeriv_yZero_inR
-- name    : GlobalTheory.Katz.SmallDeriv.yZero_inR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:22:35.171971+00:00
-- url     : https://prove2.me/theorems/2aeb63b9-b867-5009-b4d3-9a1040c414d5
-- title:
--   Small Deriv: y Zero in R
-- statement:
--   The Small Deriv construction uses the y Zero in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NotIsUnitCoeffOfCoboundarySmall.lean#L80-L89

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_fb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotIsUnitCoeffOfCoboundarySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.SmallDeriv
variable {O : Type} [CommRing O] {d : ℕ}

theorem GlobalTheory.Katz.SmallDeriv.yZero_inR (g : MvPowerSeries (Fin d) O) :
    subst yZero (inR g) = C (constantCoeff g) := by sorry
