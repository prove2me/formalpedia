-- Prove2me | solution 1 for Cycbp.adj_of_oddWalk_cycle
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:42:37.1069+00:00
-- url     : https://prove2.me/submissions/1ddf784e-8828-4594-b18c-197268b36518

import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_b5.hex_48.Thm_Cycbp_runTime_le_choose
import Theorems.hex_b8.hex_e7.Thm_Cycbp_stable_adj_of_oddWalk
import Theorems.hex_fe.hex_75.Thm_Cycbp_cv_succ_cases
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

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

open Cycbp
universe u

theorem solution {V : Type u} [Fintype V] {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {H : SimpleGraph V} (hconn : H.Connected) (hcard : k + 1 ≤ Fintype.card V)
    {f : ℕ → V} {a b : V} (hf : IsPathFn H k f a b) (hab : H.Adj a b)
    {x y : V} (hxy : x ≠ y) (w : H.Walk x y) (hw : Odd w.length) :
    (proc k H (Fintype.card V ^ 2)).Adj x y := by
  have hk0 : 0 < k := by omega
  set S := proc k H (runTime k H) with hS
  have hstab := proc_runTime_stable k H
  have hst : step k S = S := by rw [hS, ← proc_succ]; exact hstab.symm
  have hT : runTime k H ≤ Fintype.card V ^ 2 := by
    refine (runTime_le_choose k H).trans ?_
    rw [Nat.choose_two_right]
    refine (Nat.div_le_self _ _).trans ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hfin : proc k H (Fintype.card V ^ 2) = S := proc_eq_of_stable hstab _ hT
  rw [hfin]
  have hle : H ≤ S := le_proc k H _
  let c : Fin k → V := fun i => f i.val
  have hc : Function.Injective c := fun i j e => Fin.ext (hf.inj _ _ i.2 j.2 e)
  have hcyc : CycOf hk0 c S := by
    intro z
    show S.Adj (f (cv hk0 z).val) (f (cv hk0 (z + 1)).val)
    have hlt := (cv hk0 z).2
    rcases cv_succ_cases hk0 z with h | ⟨h1, h2⟩
    · rw [h]
      exact hle (hf.adj _ (by have := (cv hk0 (z + 1)).2; omega))
    · rw [h1, h2, hf.start, hf.stop]
      exact hle hab.symm
  exact stable_adj_of_oddWalk hk0 hk heven hst (hconn.mono hle) hcard hc hcyc hxy (w.mapLe hle)
    (by rw [SimpleGraph.Walk.length_mapLe]; exact hw)
