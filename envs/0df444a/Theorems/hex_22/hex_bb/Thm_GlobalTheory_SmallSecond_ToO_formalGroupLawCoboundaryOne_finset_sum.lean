-- Prove2me | Theorems.hex_22.hex_bb.Thm_GlobalTheory_SmallSecond_ToO_formalGroupLawCoboundaryOne_finset_sum
-- name    : GlobalTheory.SmallSecond.ToO.formalGroupLawCoboundaryOne_finset_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:44:26.281578+00:00
-- url     : https://prove2.me/theorems/22bbd3da-7cad-5283-a93d-c0fed4737745
-- title:
--   To O: formal Group Law Coboundary One finset sum
-- statement:
--   The To O construction uses the formal Group Law Coboundary One finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusCongruenceCombinationOverIntegers.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusCongruenceCombinationOverIntegers.lean#L30-L38

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComb
import Definitions.hex_15.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusCongruenceCombinationOverIntegers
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
open GlobalTheory GlobalTheory.SmallSecond GlobalTheory.SmallSecond.ToO

theorem GlobalTheory.SmallSecond.ToO.formalGroupLawCoboundaryOne_finset_sum {Q : Type} [CommRing Q] {d : ℕ} {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) Q}
    (h : ∀ i, constantCoeff (μ i) = 0) {ι : Type} (S : Finset ι) (f : ι → MvPowerSeries (Fin d) Q) :
    cob1 μ (∑ i ∈ S, f i) = ∑ i ∈ S, cob1 μ (f i) := by sorry
