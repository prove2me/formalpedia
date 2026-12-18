-- Prove2me | solution 1 for NSWUGHard.claim_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:52:48.739836+00:00
-- url     : https://prove2.me/submissions/27d07dba-eb8c-41e7-95ff-e39018bd84c6

import Mathlib
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes

noncomputable section
open Classical

namespace NSWUGHard.Red.C62_pf
open NSWUGHard NSWUGHard.UGInstance

theorem sum_E_univ (L : UGInstance) (F : Fin L.nA × Fin L.nB → ℝ) :
    ∑ e ∈ L.E, F e = ∑ e, if e ∈ L.E then F e else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem sum_E_byB (L : UGInstance) (F : Fin L.nA × Fin L.nB → ℝ) :
    ∑ e ∈ L.E, F e = ∑ b : Fin L.nB, ∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E), F (a, b) := by
  rw [sum_E_univ, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_filter]

theorem sum_E_byA (L : UGInstance) (F : Fin L.nA × Fin L.nB → ℝ) :
    ∑ e ∈ L.E, F e = ∑ a : Fin L.nA, ∑ b ∈ Finset.univ.filter (fun b => (a, b) ∈ L.E), F (a, b) := by
  rw [sum_E_univ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]

theorem card_nbrB (L : UGInstance) (b : Fin L.nB) :
    (Finset.univ.filter (fun a => (a, b) ∈ L.E)).card = L.degB b := by
  unfold UGInstance.degB
  refine Finset.card_nbij' (fun a => (a, b)) (fun e => e.1) ?_ ?_ ?_ ?_
  · intro a ha; simp at ha ⊢; exact ha
  · intro e he; simp at he ⊢; rw [← he.2]; exact he.1
  · intro a _; rfl
  · intro e he; simp at he; ext <;> simp [he.2]

theorem card_nbrA (L : UGInstance) (a : Fin L.nA) :
    (Finset.univ.filter (fun b => (a, b) ∈ L.E)).card = L.degA a := by
  unfold UGInstance.degA
  refine Finset.card_nbij' (fun b => (a, b)) (fun e => e.2) ?_ ?_ ?_ ?_
  · intro b hb; simp at hb ⊢; exact hb
  · intro e he; simp at he ⊢; rw [← he.2]; exact he.1
  · intro b _; rfl
  · intro e he; simp at he; ext <;> simp [he.2]

theorem cubeExp_perm {R : ℕ} (σ : Equiv.Perm (Fin R)) (g : Cube 2 R → ℝ) :
    cubeExp (q := 2) (fun x => g (x ∘ σ)) = cubeExp (q := 2) g := by
  unfold cubeExp
  congr 1
  let e : (Fin R → Fin 3) ≃ (Fin R → Fin 3) :=
    { toFun := fun x => x ∘ σ, invFun := fun x => x ∘ σ.symm,
      left_inv := fun x => by funext i; simp, right_inv := fun x => by funext i; simp }
  exact Fintype.sum_equiv e _ _ (fun x => rfl)

theorem cubeExp_fB (L : UGInstance) (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) (b : Fin L.nB) :
    cubeExp (q := 2) (L.fB f b) =
      (∑ a ∈ Finset.univ.filter (fun a => (a, b) ∈ L.E), cubeExp (q := 2) (f a)) / (L.degB b : ℝ) := by
  unfold UGInstance.fB
  have : ∀ a, cubeExp (q := 2) (f a) = cubeExp (q := 2) (fun x => f a (x ∘ ⇑(L.perm (a, b)))) :=
    fun a => (cubeExp_perm (L.perm (a, b)) (f a)).symm
  simp_rw [this]
  unfold cubeExp
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  ring

end NSWUGHard.Red.C62_pf

open NSWUGHard NSWUGHard.UGInstance NSWUGHard.Red.C62_pf in
theorem solution (L : UGInstance) (hreg : L.IsBiregular) (hE : L.E.Nonempty)
    (f : Fin L.nA → (Fin L.R → Fin 3) → ℝ) :
    (∑ b : Fin L.nB, cubeExp (q := 2) (L.fB f b)) / (L.nB : ℝ) =
      (∑ a : Fin L.nA, cubeExp (q := 2) (f a)) / (L.nA : ℝ) := by
  obtain ⟨⟨dA, hdA⟩, ⟨dB, hdB⟩⟩ := hreg
  obtain ⟨e0, he0⟩ := hE
  have hcardB : (L.E.card : ℝ) = L.nB * dB := by
    have := sum_E_byB L (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]; simp_rw [card_nbrB, hdB]; simp
  have hcardA : (L.E.card : ℝ) = L.nA * dA := by
    have := sum_E_byA L (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [this]; simp_rw [card_nbrA, hdA]; simp
  have hdA0 : (0 : ℝ) < dA := by
    have : 0 < L.degA e0.1 := Finset.card_pos.mpr ⟨e0, by simp [he0]⟩
    rw [hdA] at this; exact_mod_cast this
  have hdB0 : (0 : ℝ) < dB := by
    have : 0 < L.degB e0.2 := Finset.card_pos.mpr ⟨e0, by simp [he0]⟩
    rw [hdB] at this; exact_mod_cast this
  have hnA : (0 : ℝ) < L.nA := by
    have : 0 < L.nA := Fin.pos e0.1
    exact_mod_cast this
  have hnB : (0 : ℝ) < L.nB := by
    have : 0 < L.nB := Fin.pos e0.2
    exact_mod_cast this
  simp_rw [cubeExp_fB, hdB]
  rw [← Finset.sum_div]
  have h1 := sum_E_byB L (fun e => cubeExp (q := 2) (f e.1))
  have h2 := sum_E_byA L (fun e => cubeExp (q := 2) (f e.1))
  simp only at h1 h2
  rw [← h1, h2]
  simp_rw [Finset.sum_const, card_nbrA, hdA, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  field_simp
  have : (L.nB : ℝ) * dB = L.nA * dA := by rw [← hcardA, hcardB]
  linear_combination (-(∑ a, cubeExp (q := 2) (f a))) * this
