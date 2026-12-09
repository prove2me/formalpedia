-- Prove2me | solution 1 for Cycbp.lol_slow_pair
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:08:24.17048+00:00
-- url     : https://prove2.me/submissions/976ba609-97cb-494b-8722-bfe0e321e957

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_97.hex_af.Thm_Cycbp_C0a
import Theorems.hex_de.hex_f8.Thm_Cycbp_lol_mid

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

@[simp] theorem proc_zero (k : ℕ) (G : SimpleGraph V) : proc k G 0 = G := rfl

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem lollipop_adj {k : ℕ} {x y : Fin k} :
    (lollipop k).Adj x y ↔
      (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨ (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)) :=
  Iff.rfl

theorem lollipop_mid {k : ℕ} (v : Fin k) (h3 : 3 ≤ v.val) (_h : v.val + 2 ≤ k) :
    Mid (lollipop k) v := by
  intro w
  rw [lollipop_adj]
  omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Lemma C, slow pair.** For odd `k ≥ 5`, with `c = (k+1)/2` (the vertex `p_m`, m = (k+3)/2), the
pair `c - 1, c + 1` (= `p_{m-1}, p_{m+1}`) is not an edge after `(k-1)/2` rounds. -/
theorem solution {k : ℕ} (hk : 5 ≤ k) (hodd : k % 2 = 1) :
    ∀ j, j ≤ (k - 1) / 2 →
      ¬ (proc k (lollipop k) j).Adj ⟨(k + 1) / 2 - 1, by omega⟩ ⟨(k + 1) / 2 + 1, by omega⟩ := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  intro j
  induction j with
  | zero =>
    intro _
    rw [proc_zero, lollipop_adj]
    simp only
    omega
  | succ j ih =>
    intro hj
    let c : Fin k := ⟨(k + 1) / 2, by omega⟩
    have hc : c.val = (k + 1) / 2 := rfl
    have hmid : Mid (proc k (lollipop k) j) c := by
      rcases j with _ | i
      · rw [proc_zero]
        exact lollipop_mid c (by rw [hc]; omega) (by rw [hc]; omega)
      · exact lol_mid hk i c (by rw [hc]; omega) (by rw [hc]; omega)
    rw [proc_succ]
    refine C0a (by omega) hV (v := c) (a := ⟨(k + 1) / 2 - 1, by omega⟩) (b := ⟨(k + 1) / 2 + 1, by omega⟩)
      ((hmid _).mpr (Or.inl (by show (k + 1) / 2 - 1 + 1 = (k + 1) / 2; omega)))
      ((hmid _).mpr (Or.inr (show (k + 1) / 2 + 1 = (k + 1) / 2 + 1 from rfl))) (fun w hw => ?_) (ih (by omega))
    rw [hmid w, hc] at hw
    rcases hw with hw | hw
    · left; ext; simp only; omega
    · right; ext; simp only; omega
