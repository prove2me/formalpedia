-- Prove2me | solution 2 for Formalism.IndefR.SchurOrthogonalityAlt.to_square_integrable_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:02.148996+00:00
-- url     : https://prove2.me/submissions/d2424128-1e55-4b1c-9d03-22cfae7b89df

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_d1.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_SchurClosable
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_00.hex_20.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SchurClosable
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
theorem solution {X : Type*} [AddCommGroup X] [Module ℂ X] (L : X →ₗ[ℂ] (α → ℂ))
    (hL : ∀ w, MemLp (L w) 2 ν) (w : X) : toL2 L hL w = (hL w).toLp (L w) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
