-- Prove2me | Theorems.hex_22.hex_ba.Thm_GlobalTheory_LTTilt_isTiltOf_actT
-- name    : GlobalTheory.LTTilt.isTiltOf_actT
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:20.655168+00:00
-- url     : https://prove2.me/theorems/22ba73c2-cb89-5cf2-98a4-ab05376d012a
-- title:
--   LTTilt: is Tilt Of act T
-- statement:
--   The LTTilt construction uses the is Tilt Of act T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L318-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormLtOneOfNotIsUnit.lean#L318-L328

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
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LTTilt.isTiltOf_actT {P : LocPrime l} (AI : LocAinf l P) (g : GQ l) (f : ℕ) (π : OC l) {x : OCb l}
    {v w : ℕ → OC l} (hx : IsTiltOf f π x v) (hw : ∀ n, (w n : ℂ_[l]) = AI.actC g (v n)) :
    IsTiltOf f π (AI.actT g x) w := by sorry
