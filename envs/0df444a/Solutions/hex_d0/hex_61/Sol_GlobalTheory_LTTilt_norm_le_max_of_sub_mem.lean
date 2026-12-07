-- Prove2me | solution 1 for GlobalTheory.LTTilt.norm_le_max_of_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:50.293407+00:00
-- url     : https://prove2.me/submissions/6eaf54a4-6943-4863-a547-3d7c17c7905c

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution {a b π : OC l} (h : a - b ∈ span {π}) :
    ‖(a : ℂ_[l])‖ ≤ max ‖(b : ℂ_[l])‖ ‖(π : ℂ_[l])‖ := by
  have h1 := (mem_span_iff_norm π (a - b)).1 h
  have e : (a : ℂ_[l]) = (b : ℂ_[l]) + ((a - b : OC l) : ℂ_[l]) := by push_cast; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl h1)
end GlobalTheory.LTTilt
