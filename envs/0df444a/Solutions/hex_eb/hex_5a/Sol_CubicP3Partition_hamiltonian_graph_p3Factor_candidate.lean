-- Prove2me | solution 1 for CubicP3Partition.hamiltonian_graph_p3Factor_candidate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-09-17T10:13:19.867273+00:00
-- url     : https://prove2.me/submissions/78bda307-0476-459f-9c57-965fc4a4a11d

import Definitions.hex_f9.hex_70.Def_cubic_p3_partition_models

namespace CubicP3Partition

universe u

noncomputable section

/-- The explicit Hamiltonian-cycle construction used by the SP09 wrapper. -/
theorem hamiltonian_cycle_p3Factor_for_wrapper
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


end
end CubicP3Partition

open CubicP3Partition
universe u
theorem solution
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hHamiltonian : G.IsHamiltonian)
    (hLarge : 18 ≤ Fintype.card V)
    (hOrder : 3 ∣ Fintype.card V) : Nonempty (P3Factor G) := by
  obtain ⟨v, p, hp⟩ := hHamiltonian (by omega)
  exact hamiltonian_cycle_p3Factor_for_wrapper p hp hOrder

