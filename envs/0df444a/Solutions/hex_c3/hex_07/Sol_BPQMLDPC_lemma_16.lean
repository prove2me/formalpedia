-- Prove2me | solution 1 for BPQMLDPC.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:13:48.905885+00:00
-- url     : https://prove2.me/submissions/34d08375-3b7d-4b5f-b2f6-072a32ca596e

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_f7.hex_c2.Def_BPQMLDPC_Channels

open BPQMLDPC
open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- Relabelling the inputs of a CQ channel by a permutation does not change its channel fidelity. -/
private lemma chanFid_comp_perm {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (σ : Equiv.Perm (ZMod q)) :
    chanFid (fun u => W (σ u)) = chanFid W := by
  unfold chanFid
  congr 1
  have inner_eq : ∀ u : ZMod q,
      ∑ u' ∈ Finset.univ.erase u, rootFid (W (σ u)) (W (σ u')) =
        ∑ v ∈ Finset.univ.erase (σ u), rootFid (W (σ u)) (W v) := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ u),
      Finset.sum_erase_eq_sub (Finset.mem_univ (σ u))]
    congr 1
    exact Equiv.sum_comp σ (fun v => rootFid (W (σ u)) (W v))
  rw [Finset.sum_congr rfl (fun u _ => inner_eq u)]
  exact Equiv.sum_comp σ (fun v => ∑ v' ∈ Finset.univ.erase v, rootFid (W v) (W v'))

/-- Relabelling the inputs of a CQ channel by a permutation does not change its PGM error. -/
private lemma pgmErr_comp_perm {q : ℕ} [NeZero q] {ι : Type} [Fintype ι] [DecidableEq ι]
    (W : ZMod q → Matrix ι ι ℂ) (σ : Equiv.Perm (ZMod q)) :
    pgmErr (fun u => W (σ u)) = pgmErr W := by
  have havg : avgOut (fun u => W (σ u)) = avgOut W := by
    simp only [avgOut]
    rw [Equiv.sum_comp σ W]
  have hop : ∀ j, pgmOp (fun u => W (σ u)) j = pgmOp W (σ j) := by
    intro j
    simp only [pgmOp, havg]
  have hsum : ∑ j : ZMod q, (pgmOp (fun u => W (σ u)) j * W (σ j)).trace.re
      = ∑ j : ZMod q, (pgmOp W j * W j).trace.re := by
    rw [Finset.sum_congr rfl (fun j _ => by rw [hop j])]
    exact Equiv.sum_comp σ (fun j => (pgmOp W j * W j).trace.re)
  simp only [pgmErr]
  rw [hsum]

theorem solution {q : ℕ} [NeZero q] (hq : q.Prime) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) (a : ZMod q) (ha : a ≠ 0) :
    IsSymPSC (mulState ψ a) ∧
      (∀ l : ZMod q, gram (mulState ψ a) 0 l = gram ψ 0 (a⁻¹ * l)) ∧
      (∀ m : ZMod q, eigenList (gram (mulState ψ a)) m = eigenList (gram ψ) (a * m)) ∧
      (∃ π : Equiv.Perm (ZMod q),
        ∀ m : ZMod q, eigenList (gram (mulState ψ a)) m = eigenList (gram ψ) (π m)) ∧
      chanFid (pureChan (mulState ψ a)) = chanFid (pureChan ψ) ∧
      pgmErr (pureChan (mulState ψ a)) = pgmErr (pureChan ψ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hainv : a⁻¹ ≠ 0 := inv_ne_zero ha
  -- the relabelling `l ↦ a⁻¹ l` of the inputs
  let σ : Equiv.Perm (ZMod q) := Equiv.mulLeft₀ a⁻¹ hainv
  have hpure : pureChan (mulState ψ a) = fun u => pureChan ψ (σ u) := rfl
  -- eigen list identity
  have hmul : ∀ k, (Equiv.mulLeft₀ a ha) k = a * k := fun k => rfl
  have heig : ∀ m : ZMod q, eigenList (gram (mulState ψ a)) m = eigenList (gram ψ) (a * m) := by
    intro m
    unfold eigenList
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ a ha)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hmul k]
    simp only [gram, mulState, mul_zero]
    rw [inv_mul_cancel_left₀ ha k]
    congr 2
    ring
  refine ⟨?_, ?_, heig, ⟨Equiv.mulLeft₀ a ha, fun m => by rw [heig m]; rfl⟩, ?_, ?_⟩
  · refine ⟨fun u => hψ.1 _, ?_⟩
    intro i j
    have h := hψ.2 (a⁻¹ * i) (a⁻¹ * j)
    simp only [gram, mulState] at h ⊢
    rw [h, mul_zero, mul_sub]
  · intro l
    simp [gram, mulState]
  · rw [hpure]
    exact chanFid_comp_perm (pureChan ψ) σ
  · rw [hpure]
    exact pgmErr_comp_perm (pureChan ψ) σ
