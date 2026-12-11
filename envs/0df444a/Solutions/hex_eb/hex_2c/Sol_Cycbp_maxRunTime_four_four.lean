-- Prove2me | solution 1 for Cycbp.maxRunTime_four_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:38:48.389203+00:00
-- url     : https://prove2.me/submissions/d0149d34-de33-4e66-a4e2-693f088b87fe

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_83.hex_04.Thm_Cycbp_runTime_le_one_of_card_four
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Base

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

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The witness of one round: four vertices `x, p, q, y`, consecutive ones adjacent in `G_i`. -/
theorem adj_succ_of_four {i : ℕ} {x p q y : V} (h1 : (proc 4 G i).Adj x p)
    (h2 : (proc 4 G i).Adj p q) (h3 : (proc 4 G i).Adj q y) (hxq : x ≠ q) (hpy : p ≠ y)
    (hxy : x ≠ y) : (proc 4 G (i + 1)).Adj x y := by
  have hxp := (proc 4 G i).ne_of_adj h1
  have hpq := (proc 4 G i).ne_of_adj h2
  have hqy := (proc 4 G i).ne_of_adj h3
  let f : ℕ → V := fun t => if t = 0 then x else if t = 1 then p else if t = 2 then q else y
  have hf : IsPathFn (proc 4 G i) 4 f x y := by
    refine ⟨by norm_num, by simp [f], by simp [f], fun t ht => ?_, fun a b ha hb heq => ?_⟩
    · have ht3 : t < 3 := by omega
      interval_cases t <;> simpa [f]
    · interval_cases a <;> interval_cases b <;> simp_all [f, eq_comm]
  exact adj_succ_of_hasKPath hf.hasKPath hxy

end Cycbp

open Cycbp
open SimpleGraph

/-- **`M_{C_4}(4) = 1`.** -/
theorem solution : maxRunTime 4 4 = 1 := by
  refine le_antisymm (Finset.sup_le fun G _ => runTime_le_one_of_card_four G (by simp)) ?_
  have hadj : ∀ a b : Fin 4, a.val + 1 = b.val → (pathGraph 4).Adj a b := fun a b h => by
    rw [pathGraph_adj]; exact Or.inl h
  have h1 : (proc 4 (pathGraph 4) (0 + 1)).Adj 0 3 :=
    adj_succ_of_four (hadj 0 1 rfl) (hadj 1 2 rfl) (hadj 2 3 rfl) (by decide) (by decide)
      (by decide)
  have h0 : ¬ (proc 4 (pathGraph 4) 0).Adj 0 3 := by
    rw [proc_zero, pathGraph_adj]
    decide
  have := lt_runTime_of_adj h0 h1
  exact le_trans this (runTime_le_maxRunTime 4 _)
