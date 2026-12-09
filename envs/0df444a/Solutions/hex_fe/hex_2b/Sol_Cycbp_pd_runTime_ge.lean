-- Prove2me | solution 1 for Cycbp.pd_runTime_ge
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:39:51.920612+00:00
-- url     : https://prove2.me/submissions/2c693843-1892-4048-9217-1141ead9a71e

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Theorems.hex_2f.hex_dc.Thm_Cycbp_pd_absent
import Theorems.hex_7b.hex_46.Thm_Cycbp_pd_final_adj
import Mathlib.Tactic.LinearCombination

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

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

end Cycbp

open Cycbp

theorem solution {k ℓ r : ℕ} (hk : 4 ≤ k) (heven : Even k) (hℓ : k ^ 2 ≤ ℓ) (hr : 2 ≤ r)
    (harith : 2 * ℓ + k ^ 2 = (k - 1) ^ (r - 1) + 5 * k - 5) :
    r ≤ runTime k (PD ℓ) := by
  have hk2 : k ≤ k ^ 2 := by nlinarith
  have hA := pd_absent hk heven (by omega) hr harith
  have hP := pd_final_adj hk heven hℓ
  have := lt_runTime_of_adj hA hP
  omega
