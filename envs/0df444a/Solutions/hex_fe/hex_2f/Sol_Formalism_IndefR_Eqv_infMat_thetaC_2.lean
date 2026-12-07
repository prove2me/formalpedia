-- Prove2me | solution 2 for Formalism.IndefR.Eqv.infMat_thetaC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:02:28.705538+00:00
-- url     : https://prove2.me/submissions/30acaa92-638e-4d6d-8565-c59d80b6154c

import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_82.hex_65.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousTensMap
import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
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
theorem solution (τ : D.what₂.Tau) (h : GA D V) :
    infMat D.sp.cm.sig V.gram (thetaC D τ) h = (matA D V h).map (psiT D τ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
