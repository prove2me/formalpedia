-- Prove2me | solution 1 for CubicP3Partition.hamiltonian_graph_p3Factor_general
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-09-15T21:35:36.062116+00:00
-- url     : https://prove2.me/submissions/afb1b12f-cc8b-44f9-8baa-aff70410b679

import Definitions.hex_f9.hex_70.Def_cubic_p3_partition_models

namespace CubicP3Partition

universe u

noncomputable section

/-- The cycle-block construction, with no selector assumptions. -/
theorem hamiltonian_cycle_p3Factor_for_general_graph
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : p.IsHamiltonianCycle)
    (hOrder : 3 ∣ Fintype.card V) : Nonempty (P3Factor G) := by
  classical
  let k : Nat := Classical.choose hOrder
  have hk : Fintype.card V = 3 * k := Classical.choose_spec hOrder
  let htail := hp.isHamiltonian_tail
  have hlen : p.tail.support.length = k * 3 := by
    calc
      p.tail.support.length = Fintype.card V := htail.length_support
      _ = 3 * k := hk
      _ = k * 3 := Nat.mul_comm _ _
  let place : (Fin k × Fin 3) ≃ V :=
    finProdFinEquiv.trans ((finCongr hlen.symm).trans htail.getVertEquiv)
  refine ⟨{ blockCount := k, place := place, edge01 := ?_, edge12 := ?_ }⟩
  · intro i
    have hi : 3 * (i : Nat) < p.tail.length := by
      rw [htail.length_eq, hk]
      omega
    have hadj := p.tail.adj_getVert_succ hi
    simpa [place, finProdFinEquiv, finCongr,
      SimpleGraph.Walk.IsHamiltonian.getVertEquiv, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hadj
  · intro i
    have hi : 1 + 3 * (i : Nat) < p.tail.length := by
      rw [htail.length_eq, hk]
      omega
    have hadj := p.tail.adj_getVert_succ hi
    have hidx : 1 + 3 * (i : Nat) + 1 = 2 + 3 * (i : Nat) := by
      omega
    have hadj' : G.Adj (p.tail.getVert (1 + 3 * (i : Nat)))
        (p.tail.getVert (2 + 3 * (i : Nat))) := by
      rw [← hidx]
      exact hadj
    simpa [place, finProdFinEquiv, finCongr,
      SimpleGraph.Walk.IsHamiltonian.getVertEquiv, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hadj'

/-- A size-free graph-level Hamiltonian specialization. -/
theorem hamiltonian_graph_p3Factor_general
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hHamiltonian : G.IsHamiltonian)
    (hOrder : 3 ∣ Fintype.card V) : Nonempty (P3Factor G) := by
  have hne : Fintype.card V ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := hOrder
    omega
  obtain ⟨v, p, hp⟩ := hHamiltonian hne
  exact hamiltonian_cycle_p3Factor_for_general_graph p hp hOrder

end

end CubicP3Partition


open CubicP3Partition

universe u

noncomputable section

/-- Prove2me direct solution for the Hamiltonian sufficient condition. -/
theorem solution
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hHamiltonian : G.IsHamiltonian)
    (hOrder : 3 ∣ Fintype.card V) : Nonempty (P3Factor G) := by
  exact CubicP3Partition.hamiltonian_graph_p3Factor_general G hHamiltonian hOrder

end
