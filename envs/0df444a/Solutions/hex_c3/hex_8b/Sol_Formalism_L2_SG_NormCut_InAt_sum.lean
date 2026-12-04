-- Prove2me | solution 1 for Formalism.L2.SG.NormCut.InAt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:29:06.604149+00:00
-- url     : https://prove2.me/submissions/0d73ee45-6016-42cf-acba-da968e6d91e0

import Mathlib
import Definitions.hex_50.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianModuleBetaCongruence
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Theorems.hex_88.hex_12.Thm_Formalism_L2_SG_NormCut_InAt_add
import Theorems.hex_86.hex_de.Thm_Formalism_L2_SG_NormCut_InAt_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Pf.unitaryCongruence
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NormCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.NormCut
theorem _root_.solution {ι : Type} (t : Finset ι) (f : ι → VA X.B.I) (h : ∀ i ∈ t, InAt X.B.I X.B.g X.B.g (f i)) :
    InAt X.B.I X.B.g X.B.g (∑ i ∈ t, f i) := by
  exact Finset.sum_induction f (fun y => InAt X.B.I X.B.g X.B.g y) (fun _ _ => InAt_add X) (InAt_zero X) h
end Formalism.L2.SG.NormCut
