-- Prove2me | solution 1 for GongMSD.construction_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T00:35:52.498089+00:00
-- url     : https://prove2.me/submissions/6171fb82-26a7-493e-8e65-bbdb3e552710

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
namespace GongMSD
theorem g47_L {F : Type*} [Field F] (α : F) (a : Fin 5) (i : Fin 7) :
    mat47 α a (Fin.castAdd 7 i) = ![points7 α i ^ 2, points7 α i, 0, 0, 1] a := by
  have h1 : (Fin.castAdd 7 i : Fin 14).val / 7 = 0 := by simp [Nat.div_eq_of_lt i.isLt]
  have h2 : (⟨(Fin.castAdd 7 i : Fin 14).val % 7, Nat.mod_lt _ (by norm_num)⟩ : Fin 7) = i := by
    ext; simp [Nat.mod_eq_of_lt i.isLt]
  fin_cases a <;> simp only [mat47, h1, h2] <;> rfl
theorem g47_R {F : Type*} [Field F] (α : F) (a : Fin 5) (i : Fin 7) :
    mat47 α a (Fin.natAdd 7 i) = ![0, 0, points7 α i ^ 2, points7 α i, 1] a := by
  have h1 : (Fin.natAdd 7 i : Fin 14).val / 7 = 1 := by simp
  have h2 : (⟨(Fin.natAdd 7 i : Fin 14).val % 7, Nat.mod_lt _ (by norm_num)⟩ : Fin 7) = i := by
    ext; simp
  fin_cases a <;> simp only [mat47, h1, h2] <;> rfl
theorem g47_eq41 (α : BinField 3) (hα : α ^ 3 = α + 1) : Eq41 (mat47 α) 4 := by
  intro a b c
  rw [show (Finset.univ : Finset (Fin 14)) = Finset.univ from rfl, Fin.sum_univ_add (a := 7) (b := 7)]
  simp only [g47_L, g47_R]
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [points7, Fin.sum_univ_succ] <;> grind

theorem g47_xgen (α : BinField 3) (hα : α ^ 3 = α + 1) : IsXGenerator (mat47 α) 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have c0 := congrFun hg (Fin.castAdd 7 (0 : Fin 7))
  have c1 := congrFun hg (Fin.castAdd 7 (1 : Fin 7))
  have c6 := congrFun hg (Fin.castAdd 7 (6 : Fin 7))
  have d0 := congrFun hg (Fin.natAdd 7 (0 : Fin 7))
  have d1 := congrFun hg (Fin.natAdd 7 (1 : Fin 7))
  have d6 := congrFun hg (Fin.natAdd 7 (6 : Fin 7))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Pi.zero_apply, g47_L, g47_R] at c0 c1 c6 d0 d1 d6
  simp [points7] at c0 c1 c6 d0 d1 d6
  intro i
  fin_cases i <;> simp <;> grind

theorem g47_le1 {F : Type*} [Field F] [DecidableEq F] (v : Fin 14 → F)
    (h4 : v ⬝ᵥ (fun _ => 1) = 0) (h : hammingNorm v ≤ 1) : v = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exact hammingNorm_eq_zero.mp h0
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have key : ∀ k, k ≠ i → v k = 0 := by
      intro k hk
      by_contra hv
      have : k ∈ Finset.univ.filter (fun k => v k ≠ 0) := by simp [hv]
      rw [hi] at this; exact hk (Finset.mem_singleton.mp this)
    have hvi : v i = 0 := by
      rw [dotProduct, Finset.sum_eq_single i (fun k _ hk => by simp [key k hk]) (by simp)] at h4
      simpa using h4
    funext k
    by_cases hk : k = i
    · subst hk; exact hvi
    · exact key k hk

theorem g47_zdist (α : BinField 3) (hα : α ^ 3 = α + 1) : zDistance (mat47 α) 4 = 2 := by
  have r4 : mat47 α 4 = fun _ => 1 := by
    funext c; simp [mat47]
  have m4 : mat47 α 4 ∈ stabSpace (mat47 α) 4 := Submodule.subset_span ⟨4, by decide, rfl⟩
  have m1 : mat47 α 1 ∈ rowSpace (mat47 α) := Submodule.subset_span ⟨1, rfl⟩
  apply le_antisymm
  · set v0 : Fin 14 → BinField 3 :=
      Pi.single (Fin.castAdd 7 0) 1 + Pi.single (Fin.castAdd 7 1) 1 with hv0
    have hne : (Fin.castAdd 7 0 : Fin 14) ≠ Fin.castAdd 7 1 := by decide
    have hdot : ∀ w : Fin 14 → BinField 3, v0 ⬝ᵥ w = w (Fin.castAdd 7 0) + w (Fin.castAdd 7 1) := by
      intro w
      rw [hv0, add_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]
    have hS : IsOrthTo v0 (stabSpace (mat47 α) 4) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        have : a = 4 := Fin.ext (by have := a.isLt; change a.val = 4; omega)
        subst this
        rw [hdot, r4]; exact CharTwo.add_self_eq_zero 1
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
    have hL : ¬ IsOrthTo v0 (rowSpace (mat47 α)) := by
      intro h
      have := h _ m1
      rw [hdot, g47_L, g47_L] at this
      simp [points7] at this
      grind
    have hw : hammingNorm v0 = 2 := by
      have : Finset.univ.filter (fun k => v0 k ≠ 0) = ({Fin.castAdd 7 0, Fin.castAdd 7 1} : Finset (Fin 14)) := by
        ext k; fin_cases k <;> simp [hv0, Pi.single_apply]
      rw [hammingNorm, this]; rfl
    refine (iInf_le _ v0).trans ((iInf_le _ hS).trans ((iInf_le _ hL).trans ?_))
    rw [hw]; rfl
  · refine le_iInf fun v => le_iInf fun hS => le_iInf fun hL => ?_
    have h4 := hS _ m4
    rw [r4] at h4
    by_contra hlt
    have hv : v = 0 := g47_le1 v h4 (by
      have : (hammingNorm v : ℕ∞) < 2 := not_le.mp hlt
      have : hammingNorm v < 2 := by exact_mod_cast this
      omega)
    apply hL
    intro w _
    simp [hv]

end GongMSD

open GongMSD in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat47 α) 4 ∧ Eq41 (mat47 α) 4 ∧ zDistance (mat47 α) 4 = 2 :=
  ⟨g47_xgen α hα, g47_eq41 α hα, g47_zdist α hα⟩
