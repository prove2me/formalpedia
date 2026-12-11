-- Prove2me | solution 2 for Cycbp.adj_of_odd_path_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:32:43.999732+00:00
-- url     : https://prove2.me/submissions/e43aa4a1-54bf-47c5-94cf-faf61afa7e76

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_32.hex_d2.Thm_Cycbp_adj_of_odd_path
import Mathlib.Data.Finset.Card

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **Lemma P4.** In any graph, the ends of a path with `d` edges, `d` odd, `d ≤ 3^i`, are adjacent
after `i` rounds of the `C_4`-process. -/
theorem solution {V : Type u} {G : SimpleGraph V} {u : ℕ → V} {x y : V} {d i : ℕ}
    (hu : IsPathFn G (d + 1) u x y) (hodd : d % 2 = 1) (hd : d ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by
  rcases (by omega : d = 1 ∨ 3 ≤ d) with rfl | h3
  · have h := hu.adj 0 (by omega)
    have hs := hu.stop
    rw [hu.start] at h
    simp only [Nat.add_sub_cancel] at hs
    rw [hs] at h
    exact le_proc 4 G i h
  · have hxy : x ≠ y := by
      intro e
      have hs := hu.stop
      simp only [Nat.add_sub_cancel] at hs
      have := hu.inj 0 d (by omega) (by omega) (by rw [hu.start, hs]; exact e)
      omega
    have hi1 : 1 ≤ i := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at hd; omega
      · exact h
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
    · have hd3 : d = 3 := by simp at hd; omega
      subst hd3
      exact adj_succ_of_hasKPath (r := 0) (by rw [proc_zero]; exact hu.hasKPath) hxy
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
      refine adj_of_odd_path (k := 4) (by norm_num) ⟨2, rfl⟩ hu hodd (by omega) (by omega) ?_
      have : (3 : ℕ) ^ (j + 2) = 3 ^ j * 9 := by rw [pow_add]; norm_num
      norm_num
      omega
