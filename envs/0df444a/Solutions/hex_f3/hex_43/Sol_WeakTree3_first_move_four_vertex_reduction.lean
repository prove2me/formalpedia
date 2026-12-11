-- Prove2me | solution 1 for WeakTree3.first_move_four_vertex_reduction
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T10:24:52.322779+00:00
-- url     : https://prove2.me/submissions/c8cc85ba-11d9-4a51-8657-7b0eec68b72d

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions

namespace WeakTree3.FirstMoveAux

theorem le_sum_of_mem' : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | [], _, h => absurd h (List.not_mem_nil)
  | b :: l, a, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := le_sum_of_mem' h
      omega

/-- A label larger than the first label of every address of `t`. -/
def fresh (t : RootedTree) : Nat := (t.vertices.map fun a => a.headD 0).sum + 1

theorem not_mem_fresh (t : RootedTree) (i : Nat) : [fresh t + i] ∉ t.vertices := by
  intro h
  have : ([fresh t + i] : Address).headD 0 ≤ (t.vertices.map fun a => a.headD 0).sum :=
    le_sum_of_mem' (List.mem_map.2 ⟨_, h, rfl⟩)
  simp [fresh] at this
  omega

theorem ancestor_singleton {u : Address} {m : Nat} (h : Ancestor u [m]) : u = [] ∨ u = [m] := by
  obtain ⟨tail, ht⟩ := h
  rcases u with _ | ⟨a, rest⟩
  · exact Or.inl rfl
  · right
    simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at ht
    obtain ⟨rfl, rfl, -⟩ := ht
    rfl

/-- `t` with `n` fresh leaves attached to the root. -/
def extend (t : RootedTree) (n : Nat) : RootedTree where
  vertices := t.vertices ++ (List.range n).map fun i => [fresh t + i]
  nodup := by
    refine List.nodup_append.2 ⟨t.nodup, ?_, ?_⟩
    · exact (List.nodup_range).map _ fun a b hab h => hab (by simpa using h)
    · intro a ha b hb hab
      subst hab
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      exact not_mem_fresh t i ha
  root := List.mem_append_left _ t.root
  prefixClosed := by
    intro u v hv huv
    rcases List.mem_append.1 hv with hv | hv
    · exact List.mem_append_left _ (t.prefixClosed u v hv huv)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
      rcases ancestor_singleton huv with rfl | rfl
      · exact List.mem_append_left _ t.root
      · exact List.mem_append_right _ hv

theorem extend_length (t : RootedTree) (n : Nat) :
    (extend t n).vertices.length = t.vertices.length + n := by
  simp [extend]

theorem embeds_extend (t : RootedTree) (n : Nat) : Embeds t (extend t n) := by
  refine ⟨fun u => ⟨u.val, List.mem_append_left _ u.property⟩, ?_, ?_⟩
  · intro u v h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · intro w u v h
    exact h

end WeakTree3.FirstMoveAux

open WeakTree3 WeakTree3.FirstMoveAux in
theorem solution
    (t : RootedTree) (hle : t.vertices.length ≤ 4) :
    ∃ s : RootedTree, s.vertices.length = 4 ∧ Embeds t s := by
  refine ⟨extend t (4 - t.vertices.length), ?_, embeds_extend t _⟩
  rw [extend_length]
  omega
