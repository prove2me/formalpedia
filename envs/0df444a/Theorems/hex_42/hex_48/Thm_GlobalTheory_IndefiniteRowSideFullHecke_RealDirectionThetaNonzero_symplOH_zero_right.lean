-- Prove2me | Theorems.hex_42.hex_48.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RealDirectionThetaNonzero_symplOH_zero_right
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero.symplOH_zero_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:06:33.174356+00:00
-- url     : https://prove2.me/theorems/42484a9f-c060-5e0a-b0b4-3a8add1726c4
-- title:
--   Real Direction Theta Nonzero: sympl OH zero right
-- statement:
--   The Real Direction Theta Nonzero construction uses the sympl OH zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RealDirectionThetaNonzero.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/RealDirectionThetaNonzero.lean#L79-L80

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealDirectionThetaNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero.symplOH_zero_right (S T : HSp D) (x : WO S T) : symplOH S T x 0 = 0 := by sorry
