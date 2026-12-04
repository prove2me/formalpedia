-- Prove2me | Theorems.hex_12.hex_35.Thm_Formalism_L2_SG_Pf_GoodS_l2SG_phiOf_ne_zero_and_lt_infty
-- name    : Formalism.L2.SG.Pf.GoodS.l2SG_phiOf_ne_zero_and_lt_infty
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:10:22.833181+00:00
-- url     : https://prove2.me/theorems/1235741d-198b-58cd-8575-44386dc97b0d
-- title:
--   Good S: l2 SG phi Of ne zero and lt infty
-- statement:
--   The Good S construction uses the l2 SG phi Of ne zero and lt infty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/L2SGPhiOfNeZeroAndLtInfty.lean#L125-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/L2SGPhiOfNeZeroAndLtInfty.lean#L125-L149

import Mathlib
import Definitions.hex_ff.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGConstSmul
import Definitions.hex_98.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2RightTranslationThm
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open scoped ENNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.GoodS
variable {D : D7} {X : HidaSetting D} {θ : ℝ}

theorem Formalism.L2.SG.Pf.GoodS.l2SG_phiOf_ne_zero_and_lt_infty (C : Choice X θ) (hLF : LocFactor C) (hB : WuBessel C) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    l2SG (C.nuS u τ) (phiOf hB u τ) ≠ 0 ∧ l2SG (C.nuS u τ) (phiOf hB u τ) < ⊤ := by sorry
