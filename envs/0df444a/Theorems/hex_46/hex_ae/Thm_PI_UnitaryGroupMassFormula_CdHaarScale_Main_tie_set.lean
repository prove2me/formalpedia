-- Prove2me | Theorems.hex_46.hex_ae.Thm_PI_UnitaryGroupMassFormula_CdHaarScale_Main_tie_set
-- name    : PI.UnitaryGroupMassFormula.CdHaarScale.Main.tie_set
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T12:37:24.550808+00:00
-- url     : https://prove2.me/theorems/46ae685d-7220-4098-a985-2efdf88e8067
-- title:
--   Main: tie set
-- statement:
--   The Main construction uses the tie set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HaarScaling/MapEqSelfOfIterate.lean#L223-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HaarScaling/MapEqSelfOfIterate.lean#L223-L235

import Mathlib
import Definitions.hex_09.hex_44.Def_Formalism_PeriodIntegrals_CdHaarScale
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CdHaarScale PI.UnitaryGroupMassFormula.CdHaarScale.Main

theorem PI.UnitaryGroupMassFormula.CdHaarScale.Main.tie_set {P Q n : ℕ} {ε : Fin n → Bool} (e : Fin P ⊕ Fin Q ≃ Fin n)
    (h1 : ∀ i, ε (e (Sum.inl i)) = true) (h2 : ∀ j, ε (e (Sum.inr j)) = false)
    (A : Set (Formalism.REAL.UJ ε)) :
    {g : Formalism.BasicNotions.UpqT P Q | ∃ a ∈ A, PI.CdHaarScale.umat a = reindex e e (Formalism.BasicNotions.UpqT.mat g)} =
      (phi e h1 h2) ⁻¹' A := by sorry
