-- Prove2me | solution 2 for GroundTheory.Global.mem_euclideanIdealLattice
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:07:50.458114+00:00
-- url     : https://prove2.me/submissions/8708d58f-03d6-4568-be63-d87ab929de04

import Mathlib
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_53.hex_22.Def_GroundTheory_GlobalFields_TateThesis_LatticePoissonBasic
import Definitions.hex_6c.hex_35.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory
open scoped Classical RealInnerProductSpace nonZeroDivisors
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
theorem solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (u : euclidean.mixedSpace K) :
    u ∈ euclideanIdealLattice K I ↔ (mixedToEuclidean K).symm u ∈ idealLattice K I := by 
  exact Iff.rfl
