-- Prove2me | solution 1 for GlobalTheory.LTTilt.pow_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:22:03.571575+00:00
-- url     : https://prove2.me/submissions/8a46ae42-dc30-41fd-a5be-1ea46c994022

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
omit [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))]
namespace GlobalTheory.LTTilt
theorem _root_.solution (I : Ideal O) {a b : O} (h : a - b ∈ I) (m : ℕ) : a ^ m - b ^ m ∈ I := by
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow a b m
  rw [hc]
  exact I.mul_mem_right c h
end GlobalTheory.LTTilt
