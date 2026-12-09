-- Prove2me | solution 1 for Cycbp.lol_mid
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:07:51.144131+00:00
-- url     : https://prove2.me/submissions/a78e9a25-9f3f-4d73-9a2e-6d319ec5661f

import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Theorems.hex_89.hex_38.Thm_Cycbp_C0b
import Theorems.hex_08.hex_87.Thm_Cycbp_lol_path_end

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

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem HasKPath.exists_isPathFn {k : ℕ} {x y : V} (h : HasKPath G k x y) :
    ∃ f : ℕ → V, IsPathFn G k f x y := by
  obtain ⟨p, hp, hl⟩ := h
  refine ⟨fun i => p.getVert i, ⟨by omega, p.getVert_zero, ?_, ?_, ?_⟩⟩
  · rw [show k - 1 = p.length by omega]
    exact p.getVert_length
  · intro i hi
    exact p.adj_getVert_succ (by omega)
  · intro i j hi hj e
    rw [p.getVert_eq_support_getElem (by omega), p.getVert_eq_support_getElem (by omega)] at e
    exact (hp.support_nodup.getElem_inj_iff).mp e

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

/-- Round 1 adds no edge at `p_3, …, p_{k-1}` (values `2 … k-2`). -/
theorem lol_round1 {k : ℕ} (hk : 5 ≤ k) (v : Fin k) (h2 : 2 ≤ v.val) (h : v.val + 2 ≤ k) :
    ∀ w, (step k (lollipop k)).Adj v w → (lollipop k).Adj v w := by
  rintro w (hw | ⟨-, hp⟩)
  · exact hw
  obtain ⟨f, hf⟩ := hp.exists_isPathFn
  have := lol_path_end hk hf
  omega

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- `p_4, …` keep degree 2: after `i + 1` rounds every vertex with value in `[3+i, k-2-i]` is
adjacent exactly to its two path-neighbours. -/
theorem solution {k : ℕ} (hk : 5 ≤ k) :
    ∀ i (v : Fin k), 3 + i ≤ v.val → v.val + 2 + i ≤ k → Mid (proc k (lollipop k) (i + 1)) v := by
  have hV : Fintype.card (Fin k) = k := Fintype.card_fin k
  intro i
  induction i with
  | zero =>
    intro v h3 h w
    rw [proc_succ, proc_zero]
    constructor
    · intro hw
      have := lol_round1 hk v (by omega) (by omega) w hw
      rw [lollipop_adj] at this
      omega
    · intro hw
      exact le_step k _ ((lollipop_mid v (by omega) (by omega) w).mpr hw)
  | succ i ih =>
    intro v h3 h
    let a : Fin k := ⟨v.val - 1, by omega⟩
    let b : Fin k := ⟨v.val + 1, by omega⟩
    have hv := ih v (by omega) (by omega)
    have ha := ih a (by simp only [a]; omega) (by simp only [a]; omega)
    have hb := ih b (by simp only [b]; omega) (by simp only [b]; omega)
    have key := C0b (G := proc k (lollipop k) (i + 1)) (k := k) (by omega) hV (v := v) (a := a)
      (b := b) (a' := ⟨v.val - 2, by omega⟩) (b' := ⟨v.val + 2, by omega⟩)
      ((hv a).mpr (Or.inl (by simp only [a]; omega))) ((hv b).mpr (Or.inr rfl))
      (by intro e; have := congrArg Fin.val e; simp only [a, b] at this; omega)
      (fun w hw => by
        rw [hv w] at hw
        rcases hw with hw | hw
        · left; ext; simp only [a]; omega
        · right; ext; simp only [b]; omega)
      (fun u hu => by
        rw [ha u] at hu
        rcases hu with hu | hu
        · right; ext; simp only [a] at hu ⊢; omega
        · left; ext; simp only [a] at hu ⊢; omega)
      (fun u hu => by
        rw [hb u] at hu
        rcases hu with hu | hu
        · left; ext; simp only [b] at hu ⊢; omega
        · right; ext; simp only [b] at hu ⊢; omega)
    intro w
    rw [proc_succ]
    constructor
    · intro hw
      rcases key w hw with rfl | rfl
      · left; simp only [a]; omega
      · right; rfl
    · intro hw
      exact le_step k _ ((hv w).mpr hw)
