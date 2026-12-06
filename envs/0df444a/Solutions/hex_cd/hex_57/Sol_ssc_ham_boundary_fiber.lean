-- Prove2me | solution 1 for ssc_ham_boundary_fiber
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:33.099415+00:00
-- url     : https://prove2.me/submissions/b5c032ec-b2ad-4415-bee8-40b37a17ab71

import Definitions.hex_0d.hex_25.Def_SscHamBoundaries
import Mathlib.LinearAlgebra.Matrix.Block
import Theorems.hex_a4.hex_e6.Thm_ssc_ham_supported_cut_rank
import Theorems.hex_91.hex_8d.Thm_ssc_index_weights
open Ssc Ssc.HamCuts

private theorem changeRoot {V : Type*} (x y : V) (E : EdgeRelation V) :
    Connected x E ↔ Connected y E := by
  have step {u v : V} (h : Connected u E) : Connected v E :=
    fun w => Relation.EqvGen.trans _ _ _ (.symm _ _ (h v)) (h w)
  exact ⟨step,step⟩

theorem solution {m n : ℕ} (src dst : Fin m → Fin n) (root : Fin n) (G : Finset (Fin m))
    (A B : Finset (Fin n)) (active : (A∪B).Nonempty) (F : Finset (Finset (Fin m)))
    (chosen : ∀ S∈F, BoundaryMinimum src dst root G S)
    (tails : ∀ S∈F, S.image src=A) (heads : ∀ S∈F, S.image dst=B) :
    F.card ≤ 2^((A∪B).card-1) := by
  classical
  let U := A∪B
  obtain ⟨v,hv⟩ := active
  let anchor : U := ⟨v,hv⟩
  let edgeSet (i : F) := arcRelation src dst i.val
  let localEdges (i : F) : EdgeRelation U := fun x y => edgeSet i x.val y.val
  have liftedEdges (i : F) : embedRelation Subtype.val (localEdges i)=edgeSet i := by
    funext x y
    apply propext
    constructor
    · rintro ⟨a,b,h,rfl,rfl⟩; exact h
    · intro h
      obtain ⟨k,hk,rfl,rfl⟩ := h
      have hkA : src k∈A := tails _ i.property ▸ Finset.mem_image_of_mem src hk
      have hkB : dst k∈B := heads _ i.property ▸ Finset.mem_image_of_mem dst hk
      exact ⟨⟨src k,Finset.mem_union_left _ hkA⟩,⟨dst k,Finset.mem_union_right _ hkB⟩,⟨k,hk,rfl,rfl⟩,rfl,rfl⟩
  have good (i : F) := chosen _ i.property
  choose boundary diagonal minimal using fun i : F => (good i).2
  let w (i : F) := i.val.sum indexWeight
  let byWeight : LinearOrder F := LinearOrder.lift' w (fun i j eq => Subtype.ext ((ssc_index_weights m).1 eq))
  let : LinearOrder F := byWeight
  let M := table anchor.val (fun i : F=>embedRelation Subtype.val (localEdges i)) boundary
  have coeff (i j : F) : M i j=flag (Connected root (joined (edgeSet i) (boundary j))) := by
    change flag (Connected anchor.val (joined (embedRelation Subtype.val (localEdges i)) (boundary j)))=_
    rw [liftedEdges,changeRoot anchor.val root]
  have tri : @Matrix.IsLowerTriangular (↥F) (ZMod 2) _ byWeight.toLT M := by
    intro i j smaller
    rw [coeff]
    have fail : ¬Connected root (joined (edgeSet i) (boundary j)) := by
      intro yes
      have minimality := minimal j i.val (good i).1 ((tails _ i.property).trans (tails _ j.property).symm)
        ((heads _ i.property).trans (heads _ j.property).symm) yes
      exact not_lt_of_ge minimality (show w i<w j from smaller)
    simp [flag,fail]
  have ones (i : F) : M i i=1 := by rw [coeff]; simp [flag,edgeSet,diagonal]
  have det : M.det=1 := by rw [Matrix.det_of_isLowerTriangular M tri]; simp [ones]
  have full := Matrix.rank_of_det_ne_zero (det ▸ (one_ne_zero : (1 : ZMod 2)≠0))
  have bound := ssc_ham_supported_cut_rank (fun x : U=>x.val) anchor localEdges boundary
  change M.rank≤_ at bound
  have nu : Fintype.card U=(A∪B).card := Fintype.card_coe _
  rw [full,nu,Fintype.card_coe] at bound
  exact bound
