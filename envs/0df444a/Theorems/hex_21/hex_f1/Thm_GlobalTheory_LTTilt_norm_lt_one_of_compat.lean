-- Prove2me | Theorems.hex_21.hex_f1.Thm_GlobalTheory_LTTilt_norm_lt_one_of_compat
-- name    : GlobalTheory.LTTilt.norm_lt_one_of_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:20:13.417932+00:00
-- url     : https://prove2.me/theorems/21f1f0cc-8d5c-5e49-9095-7afe8eea5b4b
-- title:
--   LTTilt: norm lt one of compat
-- statement:
--   The LTTilt construction uses the norm lt one of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L681-L691
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L681-L691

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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB IsLocalRing
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.norm_lt_one_of_compat (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {v : ℕ → OC l}
    (hv : ∀ n, v (n + 1) ^ (l ^ fK K) - v n ∈ span {intToOC K π}) (h0 : v 0 = 0) (n : ℕ) :
    ‖(v n : ℂ_[l])‖ < 1 := by sorry
