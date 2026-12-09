-- Prove2me | solution 1 for Cycbp.far_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:34:41.283178+00:00
-- url     : https://prove2.me/submissions/0a0d3d55-65dd-475a-a156-54607c1e10b3

import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Theorems.hex_7a.hex_5e.Thm_Cycbp_PP1_adj
import Theorems.hex_9b.hex_65.Thm_Cycbp_path_up
import Theorems.hex_bd.hex_69.Thm_Cycbp_PP_top_iff
import Theorems.hex_82.hex_a2.Thm_Cycbp_topath
import Theorems.hex_8e.hex_96.Thm_Cycbp_short_odd
import Theorems.hex_71.hex_e1.Thm_Cycbp_short_k

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- r(n,k) is the least `ρ` with `n + F ≤ (k−1)^ρ`. -/
theorem r_eq_clog (n k : ℕ) : r n k = Nat.clog (k - 1) (n + F k) := rfl

theorem r_le_iff {n k ρ : ℕ} (hk : 3 ≤ k) : r n k ≤ ρ ↔ n + F k ≤ (k - 1) ^ ρ := by
  rw [r_eq_clog]
  exact Nat.clog_le_iff_le_pow (by omega)

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

open SimpleGraph

theorem PP2_of_kpath {k n : ℕ} {x y : Fin n} (hxy : x ≠ y) (h : HasKPath (PP k n 1) k x y) :
    (PP k n 2).Adj x y := by
  rw [PP, proc_succ]
  exact Or.inr ⟨hxy, h⟩

/-- `b² = F + 2b + 1`, i.e. `b² − F = 2k − 1`. -/
theorem sq_eq_F {k : ℕ} (hk5 : 5 ≤ k) : (k - 1) ^ 2 = F k + 2 * (k - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
  unfold F
  have e1 : (j + 5 - 1) ^ 2 = j * j + 8 * j + 16 := by
    rw [show j + 5 - 1 = j + 4 by omega]; ring
  have e2 : (j + 5) ^ 2 = j * j + 10 * j + 25 := by ring
  rw [e1, e2]
  omega

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} {k : ℕ}

/-- **(b)** `d` even, `k + 1 ≤ d ≤ 2k - 4`: the ends of `P_{d+1}` are adjacent in round 2 (case
`(S_{≥2})` of the round-2 lemma, `s = 2`). -/
theorem short_even (hk5 : 5 ≤ k) (hko : k % 2 = 1) {d : ℕ} (hd0 : k + 1 ≤ d) (hd1 : d + 4 ≤ 2 * k)
    (he : d % 2 = 0) : (PP k (d + 1) 2).Adj ⟨0, by omega⟩ ⟨d, by omega⟩ :=
  PP2_of_kpath (fun e => by have := congrArg Fin.val e; simp at this; omega)
    (path_up hk5 (s := 2) (p := (d - k - 1) / 2) (q := (3 * k - 5 - d) / 2) (by norm_num) (by omega)
      (by simp only; omega) (by simp only; omega))

theorem r_ge_two {k m : ℕ} (hk5 : 5 ≤ k) (hm : k ≤ m) : 2 ≤ r m k := by
  by_contra h
  have h1 : r m k ≤ 1 := by omega
  rw [r_le_iff (by omega)] at h1
  have := sq_eq_F hk5
  have : (k - 1) * 1 ≤ (k - 1) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [pow_one] at h1
  nlinarith

end Cycbp

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} {k : ℕ}

/-- **Theorem "far pairs"**, in the form used: a pair joined by a path of `G` on `m ≥ k` vertices is an
edge of `G_R` for `R = max((k+1)/2, r(m,k))`. -/
theorem solution (hk5 : 5 ≤ k) (hko : k % 2 = 1) {G : SimpleGraph V} {m : ℕ} {f : ℕ → V} {x y : V}
    (hf : IsPathFn G m f x y) (hkm : k ≤ m) :
    (proc k G (max ((k + 1) / 2) (r m k))).Adj x y := by
  apply topath hf
  have mono : ∀ {i : ℕ}, i ≤ max ((k + 1) / 2) (r m k) →
      (PP k m i).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩ →
      (PP k m (max ((k + 1) / 2) (r m k))).Adj ⟨0, hf.pos⟩ ⟨m - 1, by have := hf.pos; omega⟩ :=
    fun hi h => proc_mono k _ hi h
  rcases (by omega : m = k ∨ m = k + 1 ∨ (k + 2 ≤ m ∧ m + 3 ≤ 2 * k) ∨ 2 * k - 2 ≤ m) with
    h | h | h | h
  · subst h
    exact mono (by omega) ((PP1_adj (by omega)).mpr (by simp only; omega))
  · subst h
    exact mono (le_max_left _ _) (short_k hk5 hko)
  · obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one d with he | ho
    · exact mono (by omega) (short_even hk5 hko (by omega) (by omega) he)
    · exact mono (by omega) (short_odd (by omega) hko (by omega) (by omega) ho)
  · have h2 := r_ge_two hk5 hkm
    have htop : PP k m (r m k) = ⊤ := (PP_top_iff hk5 hko (by omega) h2).mpr ((r_le_iff (by omega)).mp le_rfl)
    refine mono (le_max_right _ _) ?_
    rw [htop]
    simp only [top_adj, ne_eq, Fin.mk.injEq]
    omega
