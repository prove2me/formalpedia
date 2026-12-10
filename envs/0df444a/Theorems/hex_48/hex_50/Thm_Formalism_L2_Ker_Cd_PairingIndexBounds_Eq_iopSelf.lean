-- Prove2me | Theorems.hex_48.hex_50.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_iopSelf
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.iopSelf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:15.634724+00:00
-- url     : https://prove2.me/theorems/4850649b-40d8-54ab-bc76-22a5b2feed0f
-- title:
--   Eq: iop Self
-- statement:
--   The Eq construction uses the iop Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/CharacterFactorUnitaryAction.lean#L12-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/CharacterFactorUnitaryAction.lean#L12-L23

import Definitions.hex_77.hex_c6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
import Definitions.hex_e0.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_CharacterFactorUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.iopSelf (D : Car) : IopSelf D := by sorry
