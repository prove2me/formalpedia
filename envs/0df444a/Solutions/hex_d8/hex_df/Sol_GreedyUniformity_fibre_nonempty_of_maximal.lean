-- Prove2me | solution 1 for GreedyUniformity.fibre_nonempty_of_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:54:48.254697+00:00
-- url     : https://prove2.me/submissions/6eccae6d-f0e6-4fb1-a90f-890d90c7e556

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_d1.hex_ab.Thm_GreedyUniformity_precedes_append_of_mem
public import Theorems.hex_e8.hex_61.Thm_GreedyUniformity_greedyOutput_eq_of_priorityCertificate
public import Theorems.hex_da.hex_91.Thm_GreedyUniformity_fibre_mem_iff


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) {I : Finset V}
    (hI : IsMaximalIndependent G I) :
    (fibre G I).Nonempty := by
  classical
  let l : List V := I.toList ++ (Finset.univ \ I).toList
  have hnodup : l.Nodup := by
    dsimp [l]
    rw [List.nodup_append']
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    rw [List.disjoint_iff_ne]
    intro a ha b hb hab
    subst b
    simp only [Finset.mem_toList, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at ha hb
    exact hb ha
  have horder : IsVertexOrder l := by
    unfold IsVertexOrder
    apply (List.perm_ext_iff_of_nodup hnodup (Finset.nodup_toList _)).2
    intro x
    by_cases hx : x ∈ I
    · simp [l, hx]
    · simp [l, hx]
  have hcert : PriorityCertificate G I l := by
    refine ⟨horder, hI, ?_⟩
    intro w hw
    rcases hI.2.2 (by simp) hw with ⟨u, hu, hadj⟩
    refine ⟨u, hu, hadj, ?_⟩
    apply precedes_append_of_mem
    · simpa [l] using hu
    · simp [l, hw]
  have hout : greedyOutput G l = I :=
    greedyOutput_eq_of_priorityCertificate G hcert
  exact ⟨l, (fibre_mem_iff G I l).2 ⟨horder, hout⟩⟩
end GreedyUniformity
