-- Prove2me | solution 1 for FMS1.maxRunningTime_cycleGraph_odd5
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T08:02:27.375817+00:00
-- url     : https://prove2.me/submissions/8d67ef30-43a4-4231-a4d4-751b4e84b700

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_23.hex_03.Thm_Cycbp_tau_path
import Theorems.hex_a8.hex_98.Thm_Cycbp_upper
import Theorems.hex_eb.hex_8d.Thm_Cycbp_lol_slow_pair
import Theorems.hex_54.hex_c5.Thm_Cycbp_lol_percolates
import Theorems.hex_c8.hex_96.Thm_FMS1_maxRunningTime_cycleGraph_eq_maxRunTime
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem F_cast {k : ℕ} (hk : 4 ≤ k) : (F k : ℤ) = (k : ℤ) ^ 2 - 4 * k + 2 := by
  unfold F
  have : 4 * k ≤ k ^ 2 := by nlinarith
  push_cast [this]
  ring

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

/-- Once the process repeats a graph it is constant from then on. -/
theorem proc_eq_of_stable {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) : ∀ j, i ≤ j → proc k G j = proc k G i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih => rw [proc_succ, ih, ← proc_succ, ← h]

/-- On a finite vertex set the process stabilises. -/
theorem exists_proc_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    ∃ i, proc k G i = proc k G (i + 1) := by
  by_contra hne
  push Not at hne
  have hsm : StrictMono (proc k G) :=
    strictMono_nat_of_lt_succ fun i =>
      lt_of_le_of_ne (proc_mono k G (Nat.le_succ i)) (hne i)
  have : Finite (SimpleGraph V) := by
    classical
    have := Fintype.ofFinite V
    infer_instance
  exact not_injective_infinite_finite _ hsm.injective

theorem proc_runTime_stable [Finite V] (k : ℕ) (G : SimpleGraph V) :
    proc k G (runTime k G) = proc k G (runTime k G + 1) :=
  Nat.sInf_mem (exists_proc_stable k G)

/-- If `G_t ≠ G_{t+1}` then τ_k(G) > t. -/
theorem lt_runTime [Finite V] {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t ≠ proc k G (t + 1)) : t < runTime k G := by
  by_contra hle
  push Not at hle
  exact h (by
    rw [proc_eq_of_stable (proc_runTime_stable k G) t hle,
      proc_eq_of_stable (proc_runTime_stable k G) (t + 1) (by omega)])

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

end Cycbp

namespace Cycbp

/-- `r n k` equals the ceiling of the real logarithm `log_{k−1}(n + F)` (for every `n`, `k`). -/
theorem r_eq_ceil_logb (n k : ℕ) :
    r n k = ⌈Real.logb ((k - 1 : ℕ) : ℝ) ((n + F k : ℕ) : ℝ)⌉₊ :=
  (Real.natCeil_logb_natCast _ _).symm

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

theorem runTime_map (f : V ↪ W) (G : SimpleGraph V) (k : ℕ) :
    runTime k (G.map f) = runTime k G := by
  unfold runTime
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, proc_map, (SimpleGraph.map_injective f).eq_iff]

end Cycbp

namespace Cycbp

open SimpleGraph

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

universe u

variable {V : Type u}

/-- A pair absent at time `T` and present at time `t` forces `τ > T`. -/
theorem lt_runTime_of_adj {V : Type u} [Finite V] {k : ℕ} {G : SimpleGraph V} {a b : V} {T t : ℕ}
    (hT : ¬ (proc k G T).Adj a b) (ht : (proc k G t).Adj a b) : T < runTime k G := by
  apply lt_runTime
  intro hst
  rcases le_or_gt T t with h | h
  · exact hT (by rw [← proc_eq_of_stable hst t h]; exact ht)
  · exact hT (proc_mono k G h.le ht)

/-- **Lemma C.** For every odd `k ≥ 5`: `⟨L_k⟩ = K_k` and `τ_k(L_k) ≥ (k+1)/2`. -/
theorem lemmaC {k : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) :
    proc k (lollipop k) (k + 1) = ⊤ ∧ (k + 1) / 2 ≤ runTime k (lollipop k) := by
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  refine ⟨lol_percolates hk5, ?_⟩
  have := lt_runTime_of_adj (lol_slow_pair hk5 hodd' ((k - 1) / 2) le_rfl)
    (by rw [lol_percolates hk5]; simp only [top_adj, ne_eq, Fin.mk.injEq]; omega)
  omega

/-- **Lemma C, consequence.** `M_{C_k}(n) ≥ (k+1)/2` for every odd `k ≥ 5` and every `n ≥ k`
(place `L_k` on the first `k` of the `n` vertices; the other vertices are isolated). -/
theorem maxRunTime_ge_lollipop {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    (k + 1) / 2 ≤ maxRunTime k n := by
  have h := runTime_le_maxRunTime k ((lollipop k).map (Fin.castLEEmb hkn))
  rw [runTime_map] at h
  exact (lemmaC hk5 hodd).2.trans h

end Cycbp

namespace Cycbp

/-- **The lower half of the headline theorem.** For odd `k ≥ 5` and `n ≥ k`:
`max((k+1)/2, r(n,k)) ≤ M_{C_k}(n)`. -/
theorem maxRunTime_ge {k n : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) (hkn : k ≤ n) :
    max ((k + 1) / 2) (r n k) ≤ maxRunTime k n := by
  have hodd' : k % 2 = 1 := Nat.odd_iff.mp hodd
  have hC := maxRunTime_ge_lollipop hk5 hodd hkn
  refine max_le hC ?_
  by_cases hn : 2 * (k - 1) ≤ n
  · rw [← tau_path hk5 hodd' hn]
    exact runTime_le_maxRunTime k (SimpleGraph.pathGraph n)
  · -- n ≤ 2k − 3: r(n,k) ≤ 2 ≤ (k+1)/2
    have h2 : r n k ≤ 2 := (r_le_iff (by omega)).mpr (by have := sq_eq_F hk5; omega)
    omega

end Cycbp

namespace Cycbp

/-- **The headline theorem.** For every odd `k ≥ 5` and every `n ≥ k`,
`M_{C_k}(n) = max((k+1)/2, ⌈log_{k−1}(n + k² − 4k + 2)⌉)`. No hypotheses beyond these. -/
theorem main (k n : ℕ) (hodd : Odd k) (hk : 5 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n = max ((k + 1) / 2) (r n k) := by
  have hko : k % 2 = 1 := Nat.odd_iff.mp hodd
  apply le_antisymm
  · exact Finset.sup_le fun G _ => upper hk hko G
  · exact maxRunTime_ge hk hodd hkn

end Cycbp

namespace FMS1

open SimpleGraph

/-- `r n k` as a real-logarithm natural ceiling, in the exact form of the statement. -/
theorem r_eq_natCeil_logb_odd5 (k n : ℕ) (hk : 5 ≤ k) :
    Cycbp.r n k =
      ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉₊ := by
  rw [Cycbp.r_eq_ceil_logb]
  have h1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [show 1 ≤ k by omega]; ring
  have h2 : ((Cycbp.F k : ℕ) : ℝ) = (k : ℝ) ^ 2 - 4 * k + 2 := by
    have := Cycbp.F_cast (show 4 ≤ k by omega)
    exact_mod_cast this
  rw [h1, Nat.cast_add, h2,
    show (n : ℝ) + ((k : ℝ) ^ 2 - 4 * k + 2) = (n : ℝ) + (k : ℝ) ^ 2 - 4 * k + 2 by ring]

end FMS1

open FMS1
open SimpleGraph

/-- Theorem 1.2, odd `k ≥ 5`: for large `n`,
`M_{C_k}(n) = ⌈log_{k-1}(n + k² - 4k + 2)⌉`. -/
theorem solution (k : ℕ) (hodd : Odd k) (hk : 5 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉ := by
  refine ⟨(k - 1) ^ k + k, fun n hn => ?_⟩
  have hkn : k ≤ n := by omega
  rw [maxRunningTime_cycleGraph_eq_maxRunTime k (by omega) n, Cycbp.main k n hodd hk hkn]
  have hr : (k + 1) / 2 ≤ Cycbp.r n k := by
    by_contra hlt
    have hle : Cycbp.r n k ≤ k := by omega
    have h := (Cycbp.r_le_iff (n := n) (ρ := k) (show 3 ≤ k by omega)).1 hle
    omega
  rw [max_eq_right hr, r_eq_natCeil_logb_odd5 k n hk]
  have hpos : 0 < ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉₊ := by
    rw [← r_eq_natCeil_logb_odd5 k n hk]; omega
  exact Int.natCast_ceil_eq_ceil (le_of_lt (Nat.ceil_pos.1 hpos))
