-- Prove2me | solution 1 for GlobalTheory.VacLoc.finiteAdele_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T21:07:36.310209+00:00
-- url     : https://prove2.me/submissions/3b10ee28-d657-4f6d-bc42-583af9956031

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvalVIndP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.VacLoc
variable {D : D7}
open scoped Classical
namespace GlobalTheory.VacLoc
theorem _root_.solution {a b : Af D.host.F} (h : ∀ v, evalV D.host.F v a = evalV D.host.F v b) : a = b :=
  RestrictedProduct.ext _ _ h
end GlobalTheory.VacLoc
