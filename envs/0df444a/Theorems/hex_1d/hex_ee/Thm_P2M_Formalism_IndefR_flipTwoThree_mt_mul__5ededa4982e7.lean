-- Prove2me | Theorems.hex_1d.hex_ee.Thm_P2M_Formalism_IndefR_flipTwoThree_mt_mul__5ededa4982e7
-- name    : P2M_Formalism_IndefR_flipTwoThree_mt_mul__5ededa4982e7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:24.759403+00:00
-- url     : https://prove2.me/theorems/1dee31a5-c511-5d98-8d5a-d16a04959488
-- title:
--   P2 M Formalism Indef R flip Two Three mt mul  5ededa4982e7: P2 M Formalism Indef R flip Two Three mt mul  5ededa4982e7
-- statement:
--   The P2 M Formalism Indef R flip Two Three mt mul  5ededa4982e7 construction uses the P2 M Formalism Indef R flip Two Three mt mul  5ededa4982e7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L25-L27

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem P2M_Formalism_IndefR_flipTwoThree_mt_mul__5ededa4982e7 (V : HSp D) (g g' : GA D V) :
    L2.Theta.mt V (g * g') = L2.Theta.mt V g * L2.Theta.mt V g' := by sorry

alias «Formalism».«IndefR».«flipTwoThree».«mt_mul'» := P2M_Formalism_IndefR_flipTwoThree_mt_mul__5ededa4982e7
