-- Prove2me | solution 2 for GlobalTheory.VolHeckeCheck.isVolMeasG_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:33.252069+00:00
-- url     : https://prove2.me/submissions/f1cc2ea3-f941-4d35-96c3-89a788ab2780

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (D : D7) (W : HSp D) (P Q : ℕ) (μ : Measure (GA D W)) :
    IsVolMeasG D W (fun _ => P) (fun _ => Q) μ ↔ IsVolMeas D W P Q μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
