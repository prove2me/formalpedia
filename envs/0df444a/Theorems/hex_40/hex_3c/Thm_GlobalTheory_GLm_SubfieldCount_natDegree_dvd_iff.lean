-- Prove2me | Theorems.hex_40.hex_3c.Thm_GlobalTheory_GLm_SubfieldCount_natDegree_dvd_iff
-- name    : GlobalTheory.GLm.SubfieldCount.natDegree_dvd_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:17:22.420429+00:00
-- url     : https://prove2.me/theorems/403cd0ad-0d3b-468f-a6e3-cdb5c1f6a6df
-- title:
--   Subfield Count: nat Degree dvd iff
-- statement:
--   The Subfield Count construction uses the nat Degree dvd iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardProperSubfieldElementsLt.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardProperSubfieldElementsLt.lean#L55-L60

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_f0.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardProperSubfieldElementsLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.SubfieldCount

theorem GlobalTheory.GLm.SubfieldCount.natDegree_dvd_iff {g : ℕ} [Fact g.Prime] (z : Formalism.CyclotomicNorms.Fbar g) (n : ℕ) :
    (minpoly (ZMod g) z).natDegree ∣ n ↔ z ^ (g ^ n) = z := by sorry
