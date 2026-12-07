-- Prove2me | Theorems.hex_33.hex_6c.Thm_GlobalTheory_LTTilt_ne_zero_of_isTiltOf
-- name    : GlobalTheory.LTTilt.ne_zero_of_isTiltOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:06.959811+00:00
-- url     : https://prove2.me/theorems/336caeb6-6add-5d9f-8055-1d55f9a1b427
-- title:
--   LTTilt: ne zero of is Tilt Of
-- statement:
--   The LTTilt construction uses the ne zero of is Tilt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L150-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L150-L158

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))]
variable (f : ℕ) (π : O)
variable {f π}

theorem GlobalTheory.LTTilt.ne_zero_of_isTiltOf (hπl : (l : O) ∈ span {π}) {v : ℕ → O} {x : PreTilt O l}
    (hx : IsTiltOf f π x v) (n : ℕ) (hn : v n ∉ span {π}) : x ≠ 0 := by sorry
