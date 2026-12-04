-- Prove2me | Theorems.hex_3d.hex_89.Thm_P2M_GlobalTheory_SchrMove_heisO_smul__bcd88cdf9b5c
-- name    : P2M_GlobalTheory_SchrMove_heisO_smul__bcd88cdf9b5c
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:58:12.259309+00:00
-- url     : https://prove2.me/theorems/3d89a681-7f70-532b-a67e-b39f532e406d
-- title:
--   P2 M Global Theory Schr Move heis O smul  bcd88cdf9b5c: P2 M Global Theory Schr Move heis O smul  bcd88cdf9b5c
-- statement:
--   The P2 M Global Theory Schr Move heis O smul  bcd88cdf9b5c construction uses the P2 M Global Theory Schr Move heis O smul  bcd88cdf9b5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionSchrodingerModelFiniteIdempotent.lean#L71-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilActionSchrodingerModelFiniteIdempotent.lean#L71-L76

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SchrMove
open GlobalTheory.SplitHecke GlobalTheory.AdelicLatMove
variable {D : D7} {S T : HSp D}

theorem P2M_GlobalTheory_SchrMove_heisO_smul__bcd88cdf9b5c (ψ : AddChar (AF D.host.F) ℂ) (x : WO S T) (c : ℂ) (f : WO S T → ℂ) :
    heisO ψ S T x (c • f) = c • heisO ψ S T x f := by sorry

alias «GlobalTheory».«SchrMove».«heisO_smul'» := P2M_GlobalTheory_SchrMove_heisO_smul__bcd88cdf9b5c
