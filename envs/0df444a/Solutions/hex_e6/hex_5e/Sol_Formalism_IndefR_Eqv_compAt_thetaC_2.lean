-- Prove2me | solution 2 for Formalism.IndefR.Eqv.compAt_thetaC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:09:56.694407+00:00
-- url     : https://prove2.me/submissions/8e14ac2d-c432-4577-837c-886c56d9d8f0

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
variable {m n : ℕ}
theorem solution (τ : D.what₂.Tau) (w : Datum.Mx D m n) : Datum.compAt (thetaC D) τ w = w.map (psiT D τ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
