-- Prove2me | solution 1 for CutwidthCircuitLB.lemma_2_2
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:40:32.588246+00:00
-- url     : https://prove2.me/submissions/d640096c-0049-4eb1-bba3-22173e3e01d8

import Mathlib
import Definitions.hex_63.hex_70.Def_CutwidthCircuitLB_ROBP
import Definitions.hex_1b.hex_e8.Def_CutwidthCircuitLB_ROBP_IsConsistentSegment
import Definitions.hex_32.hex_2e.Def_CutwidthCircuitLB_ROBP_IsAcceptingPath
import Definitions.hex_ba.hex_13.Def_CutwidthCircuitLB_ROBP_Accepts
import Definitions.hex_0c.hex_02.Def_CutwidthCircuitLB_ROBP_numEdges
import Definitions.hex_b7.hex_bc.Def_CutwidthCircuitLB_ROBP_past
import Definitions.hex_3f.hex_a3.Def_CutwidthCircuitLB_ROBP_PSet
import Definitions.hex_5b.hex_6a.Def_CutwidthCircuitLB_ROBP_QSet

namespace CutwidthCircuitLB

def triv : ROBP 0 where
  len := 0
  layerSize := fun _ => 1
  start := 0
  accept := 0
  tag := fun t => t.elim0
  edges := fun t => t.elim0
  outdeg_le := fun t => t.elim0
  tag_unique := fun j => j.elim0

theorem triv_accepts (x : Fin 0 → Bool) : triv.Accepts x :=
  ⟨fun _ => (0 : Fin 1), fun t => t.elim0, rfl, rfl, fun t => t.elim0⟩

theorem triv_numEdges : triv.numEdges = 0 := by
  simp [ROBP.numEdges, triv]

end CutwidthCircuitLB

open CutwidthCircuitLB in
theorem solution : ¬ (∀ {n : ℕ} (R : ROBP n) (K : ℝ) (hK : 1 < K)
    (hR : ∀ (i : Fin (R.len + 1)) (v : Fin (R.layerSize i)),
      ¬ (K ≤ ((R.PSet i v).ncard : ℝ) ∧ K ≤ ((R.QSet i v).ncard : ℝ))),
    (({x : Fin n → Bool | R.Accepts x}.ncard : ℕ) : ℝ) ≤ (R.numEdges : ℝ) * K ^ 2) := by
  intro h
  have hK : (1:ℝ) < 2 := by norm_num
  have key := @h 0 triv 2 hK (by
    intro i v ⟨h1, h2⟩
    have : (triv.PSet i v).ncard ≤ 1 := by
      have : Nat.card ({j // j ∈ triv.past i} → Bool) = 1 := by
        have : IsEmpty {j // j ∈ triv.past i} := ⟨fun j => j.1.elim0⟩
        simp
      calc (triv.PSet i v).ncard ≤ Nat.card ({j // j ∈ triv.past i} → Bool) := Set.ncard_le_card _
        _ = 1 := this
    have h3 : ((triv.PSet i v).ncard : ℝ) ≤ 1 := by exact_mod_cast this
    linarith)
  have hs : {x : Fin 0 → Bool | triv.Accepts x} = Set.univ := by
    ext x; simp [triv_accepts]
  rw [hs, triv_numEdges] at key
  norm_num at key
