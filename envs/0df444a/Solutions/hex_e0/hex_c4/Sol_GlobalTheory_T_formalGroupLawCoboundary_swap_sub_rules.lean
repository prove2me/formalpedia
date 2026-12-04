-- Prove2me | solution 1 for GlobalTheory.T.formalGroupLawCoboundary_swap_sub_rules
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:40:13.482059+00:00
-- url     : https://prove2.me/submissions/fa1df622-06be-4afb-b180-a9b1350e7caa

import Mathlib
import Definitions.hex_45.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySwapSubRules
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ee.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySwapSubRulesStatement
import Theorems.hex_e7.hex_fb.Thm_GlobalTheory_CobLin_sub_rules
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ (c c' : MvPowerSeries (Fin d ⊕ Fin d) R) (f f' : MvPowerSeries (Fin d) R), cob2 μ (c - c') = cob2 μ c - cob2 μ c' ∧ swap (c - c') = swap c - swap c' ∧ cob1 μ (f - f') = cob1 μ f - cob1 μ f' := by
  first | exact @GlobalTheory.CobLin.sub_rules | (intros; apply GlobalTheory.CobLin.sub_rules <;> all_goals assumption)
