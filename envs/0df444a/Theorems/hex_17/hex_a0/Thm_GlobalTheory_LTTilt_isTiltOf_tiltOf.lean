-- Prove2me | Theorems.hex_17.hex_a0.Thm_GlobalTheory_LTTilt_isTiltOf_tiltOf
-- name    : GlobalTheory.LTTilt.isTiltOf_tiltOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:09.520951+00:00
-- url     : https://prove2.me/theorems/17a02491-1cd1-5a65-b1c4-3a9f0ca9c5ca
-- title:
--   LTTilt: is Tilt Of tilt Of
-- statement:
--   The LTTilt construction uses the is Tilt Of tilt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L122-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L122-L133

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

theorem GlobalTheory.LTTilt.isTiltOf_tiltOf (hf : 0 < f) (hπl : (l : O) ∈ span {π}) (N : ℕ) (hN : π ^ N ∈ span {(l : O)})
    (v : ℕ → O) (hv : ∀ n, v (n + 1) ^ (l ^ f) - v n ∈ span {π}) :
    IsTiltOf f π (tiltOf hf hπl N hN v hv) v := by sorry
