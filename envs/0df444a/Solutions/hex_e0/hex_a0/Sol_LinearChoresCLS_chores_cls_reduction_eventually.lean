-- Prove2me | solution 1 for LinearChoresCLS.chores_cls_reduction_eventually
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Weiqiang
-- created : 2026-12-17T22:21:14.923811+00:00
-- url     : https://prove2.me/submissions/1be63b17-3538-4046-b83c-543b8debf938
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Definitions.hex_b3.hex_6a.Def_LinearChoresCLS_ChoresSearch
import Theorems.hex_8b.hex_23.Thm_CookPvsNP_tm_output_length_le
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Theorems.hex_cf.hex_61.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_of_reduces
import Theorems.hex_99.hex_90.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_either_to_kkt2d
import Theorems.hex_88.hex_ab.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_kkt2d_to_cls
import Theorems.hex_4c.hex_0a.Thm_LinearChoresCLS_chores_to_end_of_line
import Theorems.hex_f3.hex_c0.Thm_LinearChoresCLS_chores_to_iter

open NetworkEquilibriumCLS.LinearNash

-- A base of at least two lets us absorb constants and sums uniformly,
-- including at input length zero.
private theorem sizeConst (n c : ℕ) : c ≤ (n + 2)^c :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) c)

private theorem sizeSelf (n : ℕ) : n ≤ (n + 2)^1 := by
  rw [pow_one]
  omega

private theorem sizeAdd {n a b i j : ℕ}
    (ha : a ≤ (n + 2)^i) (hb : b ≤ (n + 2)^j) :
    a + b ≤ (n + 2)^(i + j + 1) := by
  have h1 := Nat.le_trans ha (Nat.pow_le_pow_right (by omega) (Nat.le_add_right i j))
  have h2 := Nat.le_trans hb (Nat.pow_le_pow_right (by omega) (Nat.le_add_left j i))
  rw [pow_succ]
  calc
    a + b ≤ (n + 2)^(i + j) + (n + 2)^(i + j) := Nat.add_le_add h1 h2
    _ = (n + 2)^(i + j) * 2 := (mul_two _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem sizePow {n a i : ℕ} (ha : a ≤ (n + 2)^i) (j : ℕ) :
    a^j ≤ (n + 2)^(i*j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left ha j

-- On Cook's machine the output length is at most the initial input
-- length plus the running time plus one cell.
private theorem machineSize {A B : Type} {f : List A → List B}
    (hf : CookPvsNP.PolyTimeComputable f) :
    ∃ d : ℕ, ∀ w, (f w).length ≤ (w.length + 2)^d := by
  obtain ⟨Γ, _, ι, κ, M, a, hM⟩ := hf
  refine ⟨a + a + 1 + 1 + 1 + 1 + 1, ?_⟩
  intro w
  have h := CookPvsNP.tm_output_length_le M (w.length^a + a) (w.map ι)
  rw [(hM w).2, List.length_map, List.length_map] at h
  have hw : w.length ^ a ≤ (w.length + 2)^a := Nat.pow_le_pow_left (by omega) a
  have he := sizeAdd (sizeAdd (sizeAdd hw (sizeConst _ a)) (sizeSelf _)) (sizeConst _ 1)
  exact Nat.le_trans h he

private theorem widenSize (d : ℕ) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ n : ℕ, (n + 2)^d ≤ (n + 1)^k + k := by
  refine ⟨2*d + 2^d, ?_⟩
  intro k hk n
  by_cases h : n = 0
  · subst n
    simp only [zero_add, one_pow]
    omega
  have hs : n + 2 ≤ (n + 1)^2 := by nlinarith [show 1 ≤ n by omega]
  calc
    (n + 2)^d ≤ ((n + 1)^2)^d := Nat.pow_le_pow_left hs d
    _ = (n + 1)^(2*d) := (pow_mul _ _ _).symm
    _ ≤ (n + 1)^k := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_trans (Nat.le_add_right _ _) hk)
    _ ≤ _ := Nat.le_add_right _ _

/-- When an intermediate answer takes at most one bit more than its instance,
a polynomial-time decoder gives a uniform bound in the original input length. -/
private theorem boundedReduction {R S : SearchProblem} (red : SearchReduces R S)
    (hs : ∀ u v, S.answer u v → v.length ≤ u.length + 1) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → SearchReduces (bounded R k) S := by
  obtain ⟨f, g, hf, hg, h⟩ := red
  obtain ⟨a, fa⟩ := machineSize hf
  obtain ⟨c, gc⟩ := machineSize hg
  obtain ⟨K, hK⟩ := widenSize ((1 + a + 1 + 4 + 1) * c)
  refine ⟨K, fun k hk => ⟨f, g, hf, hg, ?_⟩⟩
  intro x hx
  obtain ⟨hv, hd⟩ := h x hx
  refine ⟨hv, ?_⟩
  intro y hy
  refine ⟨hd y hy, ?_⟩
  have hpair : (pairCode x y).length + 2 ≤ (x.length + 2)^(1 + a + 1 + 4 + 1) := by
    have hylen := hs _ _ hy
    have hp := sizeAdd (sizeAdd (sizeSelf x.length) (fa x)) (sizeConst _ 4)
    apply Nat.le_trans _ hp
    simp only [pairCode, List.length_append, List.length_map, List.length_cons]
    omega
  exact Nat.le_trans (gc (pairCode x y))
    (Nat.le_trans (sizePow hpair c) (hK k hk x.length))

-- Each output wire consumes at least one bit of the circuit description.
private theorem wireLength (ws : List ℕ) :
    ws.length ≤ (ws.flatMap QAlgorithms.LocalHamiltonian.encBin).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h : 1 ≤ (QAlgorithms.LocalHamiltonian.encBin w).length := by
      simp only [QAlgorithms.LocalHamiltonian.encBin, List.length_append,
        List.length_cons, List.length_nil]
      omega
    omega

private theorem widthBound {C : ConstrSOSP.Circuit} (hw : C.WF) :
    C.n ≤ (ConstrSOSP.encCircuit C).length := by
  have h := wireLength C.outs
  rw [hw.2.1] at h
  simp only [ConstrSOSP.encCircuit, List.length_append]
  omega

private theorem eolLength {s t : List Bool} (ht : QuasiStrictNE.EndOfLine.answer s t) :
    t.length ≤ s.length := by
  obtain ⟨S, P, hw, _, _, _, _, _, rfl, he⟩ := ht
  rw [he.1, List.length_append]
  exact (widthBound hw).trans (Nat.le_add_right _ _)

private theorem iterLength {s t : List Bool} (ht : ConstrSOSP.Iter.answer s t) :
    t.length ≤ s.length := by
  obtain ⟨C, hw, rfl, hl, _⟩ := ht
  rw [hl]
  exact widthBound hw

-- Either-Solution adds one bit to identify the chosen branch.
private theorem eitherLength {s t : List Bool}
    (ht : (FGHS22.EitherSolution QuasiStrictNE.EndOfLine ConstrSOSP.Iter).answer s t) :
    t.length ≤ s.length + 1 := by
  obtain ⟨a, b, _, _, rfl, h⟩ := ht
  rcases h with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
  · have := eolLength hu
    simp only [List.length_cons, List.length_append]
    omega
  · have := iterLength hu
    simp only [List.length_cons, List.length_append]
    omega

theorem solution :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → SearchReduces (bounded LinearChoresCLS.choresCESearch k) clsSearch := by
  -- First use both discrete reductions with the unrestricted CE relation.
  have h := FGHS22.either_of_reduces LinearChoresCLS.choresCESearch
    QuasiStrictNE.EndOfLine ConstrSOSP.Iter
    LinearChoresCLS.chores_to_end_of_line LinearChoresCLS.chores_to_iter
  -- Bound the decoder at this stage, before passing to rational answers.
  obtain ⟨K, hK⟩ := boundedReduction h (fun _ _ ht => eitherLength ht)
  refine ⟨K, fun k hk => ?_⟩
  exact ConstrSOSP.searchReduces_trans _ _ _ (hK k hk)
    (ConstrSOSP.searchReduces_trans _ _ _ FGHS22.either_to_kkt2d FGHS22.kkt2d_to_cls)
