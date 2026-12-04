-- Prove2me | Theorems.hex_48.hex_85.Thm_P2M_GlobalTheory_ThetaMove_heisO_smul__1d49d0ae0ff1
-- name    : P2M_GlobalTheory_ThetaMove_heisO_smul__1d49d0ae0ff1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:45:41.373333+00:00
-- url     : https://prove2.me/theorems/4885d40c-babd-5af0-a3f7-72bf6f6a30ab
-- title:
--   P2 M Global Theory Theta Move heis O smul  1d49d0ae0ff1: P2 M Global Theory Theta Move heis O smul  1d49d0ae0ff1
-- statement:
--   The P2 M Global Theory Theta Move heis O smul  1d49d0ae0ff1 construction uses the P2 M Global Theory Theta Move heis O smul  1d49d0ae0ff1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepThetaDatumHalfEqSmul.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilRepThetaDatumHalfEqSmul.lean#L55-L59

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_6a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnrOffOne
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ThetaMove
open GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D}

theorem P2M_GlobalTheory_ThetaMove_heisO_smul__1d49d0ae0ff1 (ψ : AddChar (AF D.host.F) ℂ) (w : WO S T) (c : ℂ) (f : WO S T → ℂ) :
    heisO ψ S T w (c • f) = c • heisO ψ S T w f := by sorry

alias «GlobalTheory».«ThetaMove».«heisO_smul'» := P2M_GlobalTheory_ThetaMove_heisO_smul__1d49d0ae0ff1
