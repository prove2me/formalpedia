-- Prove2me | Theorems.hex_1a.hex_0b.Thm_GlobalTheory_IwaInt_det_Lc_Rc
-- name    : GlobalTheory.IwaInt.det_Lc_Rc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:46:56.562273+00:00
-- url     : https://prove2.me/theorems/1a0b29d1-ae87-59c2-b223-b0ef0c689eae
-- title:
--   Iwa Int: det Lc Rc
-- statement:
--   The Iwa Int construction uses the det Lc Rc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L227-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralEquivariantLeftInvariant.lean#L227-L295

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL

theorem GlobalTheory.IwaInt.det_Lc_Rc : ∀ (n : ℕ) (p : Fin n × Fin n × Bool → Prop) [DecidablePred p] (b : Matrix (Fin n) (Fin n) ℂ),
    IsLo b → (∀ l, 0 < b l l) →
    LinearMap.det (Lc p b) = ∏ t : {t // p t}, ‖b t.1.1 t.1.1‖ ∧
    LinearMap.det (Rc p b) = ∏ t : {t // p t}, ‖b t.1.2.1 t.1.2.1‖ := by sorry
