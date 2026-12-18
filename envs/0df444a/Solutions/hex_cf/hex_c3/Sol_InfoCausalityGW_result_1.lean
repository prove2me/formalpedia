-- Prove2me | solution 1 for InfoCausalityGW.result_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:44:48.117048+00:00
-- url     : https://prove2.me/submissions/65f8ac05-df6e-4f6f-aa63-867ca1ed0901

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld
import Definitions.hex_fc.hex_1a.Def_InfoCausalityGW_IC
import Theorems.hex_e9.hex_76.Thm_InfoCausalityGW_theorem_1
import Theorems.hex_87.hex_01.Thm_InfoCausalityGW_proposition_1
import Theorems.hex_7d.hex_39.Thm_InfoCausalityGW_proposition_2

open InfoCausalityGW
open scoped BigOperators
open Classical

/-- **Result 1** (Insufficiency of finite-length IC; arXiv:2610.06604v1, p. 3). For all finite
`n ≥ 2` and any Bell scenario, `GW_{n−1} ⊆ IC_n`. Furthermore, for all finite `n ≥ 2` there is a
behaviour `P_{n+1} ∈ GW^{(n+1,2)}_{n−1}` with `P_{n+1} ∈ IC^{(n+1,2)}_n \ Q^{(n+1,2)}_c` (5). -/
theorem solution :
    (∀ (IA IB OA OB : Type) [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
      [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] (n : ℕ), 2 ≤ n →
        ∀ P ∈ (GW (n - 1) : Set (Behavior IA IB OA OB)), InIC n P) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ P : Behavior (Fin (n + 1)) (Fin (n + 1)) (Fin 2) (Fin 2),
      P ∈ (GW (n - 1) : Set (Behavior (Fin (n + 1)) (Fin (n + 1)) (Fin 2) (Fin 2))) ∧
      InIC n P ∧ P ∉ QuantumCommuting) := by
  have part1 : ∀ (IA IB OA OB : Type) [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
      [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] (n : ℕ), 2 ≤ n →
        ∀ P ∈ (GW (n - 1) : Set (Behavior IA IB OA OB)), InIC n P := by
    intro IA IB OA OB _ _ _ _ _ _ _ _ n hn P hP
    have h := (InfoCausalityGW.theorem_1 (IA := IA) (IB := IB) (OA := OA) (OB := OB)).2
      (n - 1) (by omega) P hP
    rwa [show n - 1 + 1 = n by omega] at h
  refine ⟨part1, fun n hn => ⟨Pm (n + 1), ?_, ?_, ?_⟩⟩
  · have h := (InfoCausalityGW.proposition_1 (n + 1) (by omega)).1
    rwa [show n + 1 - 2 = n - 1 by omega] at h
  · apply part1 _ _ _ _ n hn
    have h := (InfoCausalityGW.proposition_1 (n + 1) (by omega)).1
    rwa [show n + 1 - 2 = n - 1 by omega] at h
  · exact InfoCausalityGW.proposition_2 (n + 1) (by omega)
