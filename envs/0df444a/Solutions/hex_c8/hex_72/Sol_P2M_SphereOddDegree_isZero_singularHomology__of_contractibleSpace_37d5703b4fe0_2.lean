-- Prove2me | solution 2 for P2M_SphereOddDegree_isZero_singularHomology__of_contractibleSpace_37d5703b4fe0
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:10:56.304583+00:00
-- url     : https://prove2.me/submissions/8f79f964-2255-4215-aac3-84d72030aa42

import Definitions.hex_28.hex_49.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyHomotopyInvariance
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Definitions.hex_70.hex_75.Def_NRR_OddSphereDegree_ReducedToUnreducedSphereTopHomology
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic
import Mathlib.Topology.Homotopy.Contractible



set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
noncomputable section
open SphereOddDegree
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k)
    (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IsZero ((singularHomologyℤ k).obj (TopCat.of X))  := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit' (X := X)
  have e' : ContinuousMap.HomotopyEquiv X PUnit.{1} := e
  have h0 : CategoryTheory.Limits.IsZero ((singularHomologyℤ k).obj (TopCat.of PUnit.{1})) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ k _ _ (by omega)
  let f : TopCat.of X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom e'.toFun
  let g : TopCat.of PUnit.{1} ⟶ TopCat.of X := TopCat.ofHom e'.invFun
  obtain ⟨H⟩ := e'.left_inv
  have H' : TopCat.Homotopy (f ≫ g) (𝟙 (TopCat.of X)) := H
  have key : (singularHomologyℤ k).map (f ≫ g) = (singularHomologyℤ k).map (𝟙 (TopCat.of X)) :=
    H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) k
  rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← key,
    CategoryTheory.Functor.map_comp, h0.eq_of_tgt ((singularHomologyℤ k).map f) 0, CategoryTheory.Limits.zero_comp]



