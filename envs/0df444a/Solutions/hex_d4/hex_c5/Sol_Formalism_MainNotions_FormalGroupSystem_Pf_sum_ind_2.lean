-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.sum_ind
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:11:06.251527+00:00
-- url     : https://prove2.me/submissions/2fbc838a-d91e-4582-9bb3-686c58647a6b

import Definitions.hex_2b.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_YEPEComm
import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (A : Finset ι) (f : ι → ℝ) :
    ∑ v ∈ A, f v = ∑ v, if v ∈ A then f v else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
