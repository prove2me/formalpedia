-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.boxL_ker
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:29.054926+00:00
-- url     : https://prove2.me/submissions/55a06c90-f34f-4173-94cd-671fb419cbbe

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_ThK_Dbl_TC_boxL_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
theorem solution : LinearMap.ker (boxL (A := A) (B := B)) = ⊥ := by
  classical
  refine LinearMap.ker_eq_bot'.2 fun x hx => ?_
  let e := Module.Basis.ofVectorSpace ℂ (SB A)
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left e x
  have h : ∀ i ∈ c.support, c i = 0 := fun i hi => Subtype.ext (funext fun y => by
    refine linearIndependent_iff'.1 e.linearIndependent c.support (fun i => (c i).1 y) (Subtype.ext (funext fun z => ?_)) i hi
    have := congrFun hx (z, y)
    simp only [Finsupp.sum, map_sum, boxL_tmul, Finset.sum_apply] at this
    simpa [mul_comm] using this)
  exact Finset.sum_eq_zero fun i hi => by simp [h i hi]
