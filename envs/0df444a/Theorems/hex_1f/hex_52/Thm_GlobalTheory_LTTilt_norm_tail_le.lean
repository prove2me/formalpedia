-- Prove2me | Theorems.hex_1f.hex_52.Thm_GlobalTheory_LTTilt_norm_tail_le
-- name    : GlobalTheory.LTTilt.norm_tail_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:50.238136+00:00
-- url     : https://prove2.me/theorems/1f52a2b4-6851-51a9-9467-e4fc3b0f838c
-- title:
--   LTTilt: norm tail le
-- statement:
--   The LTTilt construction uses the norm tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L523-L547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L523-L547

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.norm_tail_le (a : ℕ → OC l) (y : OC l) (W : ℂ_[l]) (h : HasSum (fun i => ((a i * y ^ i : OC l) : ℂ_[l])) W)
    (M : ℕ) : ‖W - ((∑ i ∈ Finset.range M, a i * y ^ i : OC l) : ℂ_[l])‖ ≤ ‖(y : ℂ_[l])‖ ^ M := by sorry
