-- Prove2me | Theorems.hex_04.hex_82.Thm_Formalism_L2_S_Pv_FolnerG_fG_nonneg
-- name    : Formalism.L2.S.Pv.FolnerG.fG_nonneg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:31:07.817214+00:00
-- url     : https://prove2.me/theorems/0482b4fb-bc48-57b4-9f1c-374db1b8a3ac
-- title:
--   Folner G: f G nonneg
-- statement:
--   The Folner G construction uses the f G nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerG2.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/FolnerG2.lean#L24-L28

import Mathlib
import Definitions.hex_54.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerS2
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerG2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.FolnerG
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW PI.QuotSetU.UnitaryGroupMassFormula.ModW PI.QuotSetU.UnitaryGroupMassFormula.ModW.MG
  Formalism.L2.S.Pv.FolnerAbs Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.S.Pv.FolnerS
variable {k r : ℕ} {ι : Type} [Fintype ι] (z : ι → Fin (2 * r + k + 1) → ℂ)
variable {z}

theorem Formalism.L2.S.Pv.FolnerG.fG_nonneg (z0 : Fin (2 * r + k + 1) → ℂ) (g : GH k r) : 0 ≤ fG k r z0 g := by sorry
