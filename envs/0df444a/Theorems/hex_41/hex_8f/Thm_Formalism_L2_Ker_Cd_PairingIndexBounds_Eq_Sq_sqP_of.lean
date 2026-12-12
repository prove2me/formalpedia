-- Prove2me | Theorems.hex_41.hex_8f.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Sq_sqP_of
-- name    : Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Sq.sqP_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:02.787917+00:00
-- url     : https://prove2.me/theorems/418f8dd4-c73e-58df-9c01-28c5737e0e5a
-- title:
--   Sq: sq P of
-- statement:
--   The Sq construction uses the sq P of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SqFinal.lean#L15-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/SqFinal.lean#L15-L35

import Definitions.hex_67.hex_5e.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqFacts
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
import Definitions.hex_53.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqFinal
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Sq
open Formalism.L2.PairingIndexBounds.Eq.Sq Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Sq.sqP_of {B : Cd.Base D cc δ} (hL : B.LatAll) (hS : SqSplit B) : SqP D B.tor := by sorry
