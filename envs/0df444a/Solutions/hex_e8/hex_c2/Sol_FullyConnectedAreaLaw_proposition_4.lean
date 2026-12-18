-- Prove2me | solution 1 for FullyConnectedAreaLaw.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:57:14.825996+00:00
-- url     : https://prove2.me/submissions/a1a5dcd9-8c9a-4ead-b736-35053543aa32

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_a0.hex_63.Def_FullyConnectedAreaLaw_RE
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness
import Theorems.hex_13.hex_a4.Thm_FullyConnectedAreaLaw_proposition_1

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open scoped BigOperators Matrix Matrix.Norms.L2Operator

noncomputable section

open FullyConnectedAreaLaw
open Classical

namespace P3Aux

variable {n d : ℕ}

/-! ### Product operators -/

lemma prodOp_mul (f g : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (prodOp f : Op n d) * prodOp g = prodOp (fun i => f i * g i) := by
  ext x z
  simp only [Matrix.mul_apply, prodOp]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i s => f i (x i) s * g i s (z i))]

lemma prodOp_one : (prodOp (fun _ : Fin n => (1 : Matrix (Fin d) (Fin d) ℂ)) : Op n d) = 1 := by
  ext x y
  simp only [prodOp, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma prodOp_conjTranspose (f : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    (prodOp f : Op n d)ᴴ = prodOp (fun i => (f i)ᴴ) := by
  ext x y
  simp [prodOp, Matrix.conjTranspose_apply, star_prod]

lemma prodOp_eq_zero (f : Fin n → Matrix (Fin d) (Fin d) ℂ) (i : Fin n) (hi : f i = 0) :
    (prodOp f : Op n d) = 0 := by
  ext x y
  simp only [prodOp, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; rfl)

lemma siteOp_eq (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i u : Op n d) = prodOp (Function.update (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)) i u) := by
  ext x y
  simp only [siteOp, prodOp]
  rw [Fintype.prod_eq_mul_prod_compl i]
  simp only [Function.update_self]
  have : ∀ j ∈ ({i}ᶜ : Finset (Fin n)),
      Function.update (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)) i u j (x j) (y j) =
        if x j = y j then 1 else 0 := by
    intro j hj
    rw [Finset.mem_compl, Finset.mem_singleton] at hj
    rw [Function.update_of_ne hj, Matrix.one_apply]
  rw [Finset.prod_congr rfl this, Finset.prod_boole]
  by_cases h : ∀ j, j ≠ i → x j = y j
  · rw [if_pos h, if_pos]
    · ring
    · intro j hj
      rw [Finset.mem_compl, Finset.mem_singleton] at hj
      exact h j hj
  · rw [if_neg h, if_neg]
    · ring
    · intro hc
      apply h
      intro j hj
      exact hc j (by rw [Finset.mem_compl, Finset.mem_singleton]; exact hj)

lemma siteOp_add (i : Fin n) (u v : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i u : Op n d) + siteOp i v = siteOp i (u + v) := by
  ext x y
  simp only [siteOp, Matrix.add_apply]
  split_ifs <;> simp

lemma siteOp_one (i : Fin n) : (siteOp i (1 : Matrix (Fin d) (Fin d) ℂ) : Op n d) = 1 := by
  rw [siteOp_eq]
  have : Function.update (fun _ => (1 : Matrix (Fin d) (Fin d) ℂ)) i 1 = fun _ => 1 := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [this, prodOp_one]

lemma siteOp_mul (i : Fin n) (u v : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i u : Op n d) * siteOp i v = siteOp i (u * v) := by
  rw [siteOp_eq, siteOp_eq, siteOp_eq, prodOp_mul]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

lemma siteOp_comm (i j : Fin n) (hij : i ≠ j) (u v : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i u : Op n d) * siteOp j v = siteOp j v * siteOp i u := by
  rw [siteOp_eq, siteOp_eq, prodOp_mul, prodOp_mul]
  congr 1
  funext l
  by_cases hli : l = i
  · subst hli; simp [hij]
  · by_cases hlj : l = j
    · subst hlj; simp [hli]
    · simp [hli, hlj]

lemma siteOp_conjTranspose (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i u : Op n d)ᴴ = siteOp i uᴴ := by
  rw [siteOp_eq, siteOp_eq, prodOp_conjTranspose]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-! ### Single-site projectors -/

lemma unit_inner (e : Fin d → ℂ) (he : vnorm e = 1) : ∑ s, star (e s) * e s = 1 := by
  unfold vnorm at he
  have h1 : ∑ s, Complex.normSq (e s) = 1 := by
    have h0 : 0 ≤ ∑ s, Complex.normSq (e s) := Finset.sum_nonneg (fun s _ => Complex.normSq_nonneg _)
    have := Real.sqrt_eq_one.mp he
    exact this
  have : ∑ s, star (e s) * e s = ((∑ s, Complex.normSq (e s) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Complex.normSq_eq_conj_mul_self]
    rfl
  rw [this, h1]
  simp

lemma Ploc_mul (e : Fin d → ℂ) (he : vnorm e = 1) : Ploc e * Ploc e = Ploc e := by
  ext x y
  simp only [Ploc, ketbra, Matrix.mul_apply]
  have : ∀ s, e x * star (e s) * (e s * star (e y)) = e x * star (e y) * (star (e s) * e s) := by
    intro s; ring
  simp_rw [this]
  rw [← Finset.mul_sum, unit_inner e he, mul_one]

lemma Ploc_herm (e : Fin d → ℂ) : (Ploc e)ᴴ = Ploc e := by
  ext x y
  simp [Ploc, ketbra, Matrix.conjTranspose_apply, mul_comm]

lemma Qloc_herm (e : Fin d → ℂ) : (Qloc e)ᴴ = Qloc e := by
  unfold Qloc
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Ploc_herm]

lemma Qloc_mul (e : Fin d → ℂ) (he : vnorm e = 1) : Qloc e * Qloc e = Qloc e := by
  unfold Qloc
  rw [sub_mul, mul_sub, mul_sub, Ploc_mul e he]
  simp

lemma PQ_zero (e : Fin d → ℂ) (he : vnorm e = 1) : Ploc e * Qloc e = 0 := by
  unfold Qloc; rw [mul_sub, Ploc_mul e he]; simp

lemma QP_zero (e : Fin d → ℂ) (he : vnorm e = 1) : Qloc e * Ploc e = 0 := by
  unfold Qloc; rw [sub_mul, Ploc_mul e he]; simp


/-! ### Site projectors `P_i`, `Q_i` and sector projectors -/

section Proj

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

lemma PQ_add (i : Fin n) : Pproj e i + Qproj e i = 1 := by
  unfold Pproj Qproj
  rw [siteOp_add, Qloc, add_sub_cancel, siteOp_one]

include he in
lemma P_mul (i : Fin n) : Pproj e i * Pproj e i = Pproj e i := by
  unfold Pproj; rw [siteOp_mul, Ploc_mul _ (he i)]

include he in
lemma Q_mul (i : Fin n) : Qproj e i * Qproj e i = Qproj e i := by
  unfold Qproj; rw [siteOp_mul, Qloc_mul _ (he i)]

lemma P_herm (i : Fin n) : (Pproj e i)ᴴ = Pproj e i := by
  unfold Pproj; rw [siteOp_conjTranspose, Ploc_herm]

lemma Q_herm (i : Fin n) : (Qproj e i)ᴴ = Qproj e i := by
  unfold Qproj; rw [siteOp_conjTranspose, Qloc_herm]

lemma PP_comm (i j : Fin n) (hij : i ≠ j) : Pproj e i * Pproj e j = Pproj e j * Pproj e i :=
  siteOp_comm i j hij _ _

lemma PQ_comm (i j : Fin n) (hij : i ≠ j) : Pproj e i * Qproj e j = Qproj e j * Pproj e i :=
  siteOp_comm i j hij _ _

lemma QP_comm (i j : Fin n) (hij : i ≠ j) : Qproj e i * Pproj e j = Pproj e j * Qproj e i :=
  siteOp_comm i j hij _ _

lemma QQ_comm (i j : Fin n) (hij : i ≠ j) : Qproj e i * Qproj e j = Qproj e j * Qproj e i :=
  siteOp_comm i j hij _ _

include he in
lemma sector_mul_self (S : Finset (Fin n)) : sectorProj e S * sectorProj e S = sectorProj e S := by
  unfold sectorProj
  rw [prodOp_mul]
  congr 1
  funext i
  split_ifs
  · exact Qloc_mul _ (he i)
  · exact Ploc_mul _ (he i)

lemma sector_herm (S : Finset (Fin n)) : (sectorProj e S)ᴴ = sectorProj e S := by
  unfold sectorProj
  rw [prodOp_conjTranspose]
  congr 1
  funext i
  split_ifs
  · exact Qloc_herm _
  · exact Ploc_herm _

include he in
lemma sector_mul_ne (S T : Finset (Fin n)) (hST : S ≠ T) :
    sectorProj e S * sectorProj e T = 0 := by
  unfold sectorProj
  rw [prodOp_mul]
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra hc
    push Not at hc
    exact hST (Finset.ext hc)
  apply prodOp_eq_zero _ i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := fun h => hi ⟨fun _ => h, fun _ => hS⟩
    simp only [hS, hT, if_true, if_false]
    exact QP_zero _ (he i)
  · have hT : i ∈ T := by tauto
    simp only [hS, hT, if_true, if_false]
    exact PQ_zero _ (he i)

lemma sector_sum : ∑ S : Finset (Fin n), sectorProj e S = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  have h1 : (1 : Op n d) x y = ∏ i, (Qloc (e i) + Ploc (e i)) (x i) (y i) := by
    have : ∀ i, Qloc (e i) + Ploc (e i) = 1 := fun i => by unfold Qloc; abel
    simp_rw [this]
    rw [← prodOp_one]
    rfl
  rw [h1]
  simp only [Matrix.add_apply]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp only [sectorProj, prodOp]
  have hf : ∀ i, (if i ∈ S then Qloc (e i) else Ploc (e i)) (x i) (y i) =
      if i ∈ S then Qloc (e i) (x i) (y i) else Ploc (e i) (x i) (y i) := by
    intro i; split_ifs <;> rfl
  rw [Finset.prod_congr rfl (fun i _ => hf i), Finset.prod_ite]
  congr 1
  · apply Finset.prod_congr (by ext j; simp) (fun _ _ => rfl)
  · apply Finset.prod_congr (by ext j; simp) (fun _ _ => rfl)

include he in
lemma Q_sector (i : Fin n) (S : Finset (Fin n)) :
    Qproj e i * sectorProj e S = if i ∈ S then sectorProj e S else 0 := by
  unfold Qproj sectorProj
  rw [siteOp_eq, prodOp_mul]
  split_ifs with hi
  · congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp [hi, Qloc_mul _ (he j)]
    · simp [hj]
  · apply prodOp_eq_zero _ i
    simp [hi, QP_zero _ (he i)]

end Proj


/-! ### Sandwich formula for site operators -/

lemma sum_agree (x : Cfg n d) (i : Fin n) (f : Cfg n d → ℂ) :
    ∑ x' : Cfg n d, (if (∀ j, j ≠ i → x j = x' j) then f x' else 0) =
      ∑ s : Fin d, f (Function.update x i s) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun x' _ => x' i) (fun s _ => Function.update x i s) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro s _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj => ?_⟩
    rw [Function.update_of_ne hj]
  · intro x' hx'
    rw [Finset.mem_filter] at hx'
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hx'.2 j hj
  · intro s _; simp
  · intro x' hx'
    rw [Finset.mem_filter] at hx'
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact (hx'.2 j hj).symm

lemma sum_agree' (y : Cfg n d) (i : Fin n) (f : Cfg n d → ℂ) :
    ∑ y' : Cfg n d, (if (∀ j, j ≠ i → y' j = y j) then f y' else 0) =
      ∑ t : Fin d, f (Function.update y i t) := by
  rw [← sum_agree y i f]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  have : (∀ j, j ≠ i → y' j = y j) ↔ (∀ j, j ≠ i → y j = y' j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  simp only [this]

lemma sandwich (i : Fin n) (b c : Matrix (Fin d) (Fin d) ℂ) (X : Op n d) (x y : Cfg n d) :
    (siteOp i b * X * siteOp i c) x y =
      ∑ s : Fin d, ∑ t : Fin d, b (x i) s * X (Function.update x i s) (Function.update y i t) *
        c t (y i) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ y', (siteOp i b * X) x y' = ∑ s : Fin d, b (x i) s * X (Function.update x i s) y' := by
    intro y'
    rw [Matrix.mul_apply]
    simp only [siteOp]
    have : ∀ x' : Cfg n d, (if (∀ j, j ≠ i → x j = x' j) then b (x i) (x' i) else 0) * X x' y' =
        if (∀ j, j ≠ i → x j = x' j) then b (x i) (x' i) * X x' y' else 0 := by
      intro x'; split_ifs <;> simp
    simp_rw [this]
    rw [sum_agree x i (fun x' => b (x i) (x' i) * X x' y')]
    simp
  simp_rw [h1]
  simp only [siteOp]
  have : ∀ y' : Cfg n d, (∑ s : Fin d, b (x i) s * X (Function.update x i s) y') *
      (if (∀ j, j ≠ i → y' j = y j) then c (y' i) (y i) else 0) =
      if (∀ j, j ≠ i → y' j = y j) then
        (∑ s : Fin d, b (x i) s * X (Function.update x i s) y') * c (y' i) (y i) else 0 := by
    intro y'; split_ifs <;> simp
  simp_rw [this]
  rw [sum_agree' y i (fun y' => (∑ s : Fin d, b (x i) s * X (Function.update x i s) y') *
    c (y' i) (y i))]
  simp only [Function.update_self, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma sum4_comm (F : Fin d → Fin d → Fin d → Fin d → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ f, F a b c f = ∑ c, ∑ f, ∑ a, ∑ b, F a b c f := by
  calc ∑ a, ∑ b, ∑ c, ∑ f, F a b c f = ∑ a, ∑ c, ∑ b, ∑ f, F a b c f :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ f, ∑ b, F a b c f :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ f, ∑ b, F a b c f := Finset.sum_comm
    _ = ∑ c, ∑ f, ∑ a, ∑ b, F a b c f := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

/-! ### The maps `E_i`, `R_i` -/

section Maps

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

lemma conj_P (i : Fin n) (X : Op n d) (x y : Cfg n d) :
    (Pproj e i * X * Pproj e i) x y = e i (x i) * star (e i (y i)) *
      ∑ s : Fin d, ∑ t : Fin d, star (e i s) * X (Function.update x i s) (Function.update y i t) *
        e i t := by
  unfold Pproj
  rw [sandwich]
  simp only [Ploc, ketbra]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

include he in
lemma P_R_P (i : Fin n) (Φ : Op n d) : Pproj e i * Rmap e i Φ * Pproj e i = 0 := by
  unfold Rmap
  rw [mul_sub, sub_mul]
  rw [sub_eq_zero]
  ext x y
  rw [conj_P, conj_P]
  congr 1
  simp only [Emap, Function.update_self, Function.update_idem]
  have : ∀ s t : Fin d, star (e i s) *
      (if s = t then ∑ s' : Fin d, ∑ t' : Fin d, star (e i s') *
        Φ (Function.update x i s') (Function.update y i t') * e i t' else 0) * e i t =
      if s = t then star (e i s) * e i s * (∑ s' : Fin d, ∑ t' : Fin d, star (e i s') *
        Φ (Function.update x i s') (Function.update y i t') * e i t') else 0 := by
    intro s t
    split_ifs with hst
    · subst hst; ring
    · simp
  simp_rw [this]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, unit_inner _ (he i), one_mul]

lemma P_E_P (i j : Fin n) (hij : i ≠ j) (Φ : Op n d) :
    Pproj e i * Emap e j Φ * Pproj e i = Emap e j (Pproj e i * Φ * Pproj e i) := by
  ext x y
  rw [conj_P]
  simp only [Emap]
  have hxj : ∀ s : Fin d, Function.update x i s j = x j := fun s => Function.update_of_ne hij.symm _ _
  have hyj : ∀ t : Fin d, Function.update y i t j = y j := fun t => Function.update_of_ne hij.symm _ _
  simp only [hxj, hyj]
  split_ifs with hxy
  · simp only [conj_P]
    have hxi : ∀ s' : Fin d, Function.update x j s' i = x i := fun s' => Function.update_of_ne hij _ _
    have hyi : ∀ t' : Fin d, Function.update y j t' i = y i := fun t' => Function.update_of_ne hij _ _
    simp only [hxi, hyi]
    have hc : ∀ (s s' : Fin d) (z : Cfg n d),
        Function.update (Function.update z i s) j s' = Function.update (Function.update z j s') i s :=
      fun s s' z => Function.update_comm hij.symm _ _ _ |>.symm
    simp only [hc]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [sum4_comm]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    refine Finset.sum_congr rfl (fun t' _ => ?_)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    refine Finset.sum_congr rfl (fun t _ => ?_)
    ring
  · simp

lemma P_Rj_P (i j : Fin n) (hij : i ≠ j) (Φ : Op n d) :
    Pproj e i * Rmap e j Φ * Pproj e i = Rmap e j (Pproj e i * Φ * Pproj e i) := by
  unfold Rmap
  rw [mul_sub, sub_mul, P_E_P e i j hij]

end Maps


/-! ### Bilinear estimates -/

section Bil

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

lemma norm_eq (X : Op n d) : ‖X‖ = ‖TT X‖ := rfl

lemma apply_le (X : Op n d) (v : EuclideanSpace ℂ (Cfg n d)) : ‖TT X v‖ ≤ ‖X‖ * ‖v‖ := by
  rw [norm_eq]; exact (TT X).le_opNorm v

lemma inner_le (X : Op n d) (ψ φ : EuclideanSpace ℂ (Cfg n d)) :
    ‖inner ℂ ψ (TT X φ)‖ ≤ ‖X‖ * ‖ψ‖ * ‖φ‖ := by
  calc ‖inner ℂ ψ (TT X φ)‖ ≤ ‖ψ‖ * ‖TT X φ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ‖ * (‖X‖ * ‖φ‖) := mul_le_mul_of_nonneg_left (apply_le X φ) (norm_nonneg _)
    _ = ‖X‖ * ‖ψ‖ * ‖φ‖ := by ring

lemma bil_le (X : Op n d) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ψ φ : EuclideanSpace ℂ (Cfg n d), ‖inner ℂ ψ (TT X φ)‖ ≤ C * ‖ψ‖ * ‖φ‖) : ‖X‖ ≤ C := by
  rw [norm_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun φ => ?_)
  by_cases h0 : TT X φ = 0
  · rw [h0, norm_zero]; positivity
  have hpos : 0 < ‖TT X φ‖ := norm_pos_iff.mpr h0
  have h1 := h (TT X φ) φ
  have h2 : ‖inner ℂ (TT X φ) (TT X φ)‖ = ‖TT X φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [h2] at h1
  have : ‖TT X φ‖ * ‖TT X φ‖ ≤ ‖TT X φ‖ * (C * ‖φ‖) := by nlinarith
  exact le_of_mul_le_mul_left this hpos

lemma inner_mul (A B : Op n d) (ψ φ : EuclideanSpace ℂ (Cfg n d)) :
    inner ℂ ψ (TT (A * B) φ) = inner ℂ (TT Aᴴ ψ) (TT B φ) := by
  rw [map_mul, ContinuousLinearMap.mul_apply]
  have : TT Aᴴ = ContinuousLinearMap.adjoint (TT A) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rfl
  rw [this, ContinuousLinearMap.adjoint_inner_left]

lemma re_inner_self (v : EuclideanSpace ℂ (Cfg n d)) : (inner ℂ v v).re = ‖v‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) v
  simpa using this

lemma norm_sq_proj (Q : Op n d) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q) (v : EuclideanSpace ℂ (Cfg n d)) :
    ‖TT Q v‖ ^ 2 = (inner ℂ v (TT Q v)).re := by
  have h := inner_mul Q Q v v
  rw [hQQ, hQ] at h
  rw [h, re_inner_self]

/-- A map `Φ ↦ Σ_u B_u Φ B_uᴴ` with `Σ_u B_u B_uᴴ = 1` is contractive. -/
lemma kraus_le {ι : Type*} [Fintype ι] (B : ι → Op n d) (hB : ∑ u, B u * (B u)ᴴ = 1) (Φ : Op n d) :
    ‖∑ u, B u * Φ * (B u)ᴴ‖ ≤ ‖Φ‖ := by
  apply bil_le _ _ (norm_nonneg _)
  intro ψ φ
  have hsq : ∀ v : EuclideanSpace ℂ (Cfg n d), ∑ u, ‖TT (B u)ᴴ v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro v
    have : ∀ u, ‖TT (B u)ᴴ v‖ ^ 2 = (inner ℂ v (TT (B u * (B u)ᴴ) v)).re := by
      intro u
      rw [inner_mul, re_inner_self]
    simp_rw [this]
    rw [← Complex.re_sum]
    rw [show ∑ u, inner ℂ v (TT (B u * (B u)ᴴ) v) = inner ℂ v (TT (∑ u, B u * (B u)ᴴ) v) by
      rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum]]
    rw [hB, map_one, ContinuousLinearMap.one_apply, re_inner_self]
  rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum]
  calc ‖∑ u, inner ℂ ψ (TT (B u * Φ * (B u)ᴴ) φ)‖
      ≤ ∑ u, ‖inner ℂ ψ (TT (B u * Φ * (B u)ᴴ) φ)‖ := norm_sum_le _ _
    _ ≤ ∑ u, ‖Φ‖ * (‖TT (B u)ᴴ ψ‖ * ‖TT (B u)ᴴ φ‖) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        rw [mul_assoc, inner_mul, map_mul, ContinuousLinearMap.mul_apply]
        calc ‖inner ℂ (TT (B u)ᴴ ψ) (TT Φ (TT (B u)ᴴ φ))‖
            ≤ ‖Φ‖ * ‖TT (B u)ᴴ ψ‖ * ‖TT (B u)ᴴ φ‖ := inner_le _ _ _
          _ = _ := by ring
    _ = ‖Φ‖ * ∑ u, ‖TT (B u)ᴴ ψ‖ * ‖TT (B u)ᴴ φ‖ := by rw [Finset.mul_sum]
    _ ≤ ‖Φ‖ * (Real.sqrt (∑ u, ‖TT (B u)ᴴ ψ‖ ^ 2) * Real.sqrt (∑ u, ‖TT (B u)ᴴ φ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (norm_nonneg _)
    _ = ‖Φ‖ * ‖ψ‖ * ‖φ‖ := by
        rw [hsq, hsq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring

end Bil


/-! ### Norm bounds for `E_i`, `R_i` and the RE terms -/

section REterms

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

lemma siteOp_sum {ι : Type*} [Fintype ι] (i : Fin n) (f : ι → Matrix (Fin d) (Fin d) ℂ) :
    ∑ u, (siteOp i (f u) : Op n d) = siteOp i (∑ u, f u) := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [siteOp]
  split_ifs with h
  · rw [Matrix.sum_apply]
  · simp

/-- Kraus operators of `E_i`. -/
def Bk (i : Fin n) (u : Fin d) : Op n d := siteOp i (ketbra (Pi.single u 1) (e i))

lemma single_sum (a b : Fin d) :
    ∑ u : Fin d, (Pi.single u (1 : ℂ) : Fin d → ℂ) a * star ((Pi.single u (1 : ℂ) : Fin d → ℂ) b) =
      if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_mul]
    by_cases h : a = b
    · subst h; rw [Pi.single_eq_same, star_one, if_pos rfl]
    · rw [Pi.single_eq_of_ne (Ne.symm h), star_zero, if_neg h]
  · intro u _ hu
    rw [Pi.single_eq_of_ne (Ne.symm hu), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Emap_kraus (i : Fin n) (Φ : Op n d) :
    Emap e i Φ = ∑ u, Bk e i u * Φ * (Bk e i u)ᴴ := by
  ext x y
  rw [Matrix.sum_apply]
  set K := ∑ s : Fin d, ∑ t : Fin d, star (e i s) * Φ (Function.update x i s) (Function.update y i t) *
    e i t with hK
  have hterm : ∀ u, (Bk e i u * Φ * (Bk e i u)ᴴ) x y =
      ((Pi.single u (1 : ℂ) : Fin d → ℂ) (x i) * star ((Pi.single u (1 : ℂ) : Fin d → ℂ) (y i))) * K := by
    intro u
    simp only [Bk, siteOp_conjTranspose]
    rw [sandwich, hK, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [ketbra, Matrix.conjTranspose_apply, star_mul', star_star]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, single_sum]
  simp only [Emap]
  split_ifs <;> simp [hK]

include he in
lemma Bk_sum (i : Fin n) : ∑ u, Bk e i u * (Bk e i u)ᴴ = 1 := by
  simp only [Bk, siteOp_conjTranspose, siteOp_mul]
  rw [siteOp_sum]
  have : ∑ u : Fin d, ketbra (Pi.single u (1 : ℂ)) (e i) * (ketbra (Pi.single u (1 : ℂ)) (e i))ᴴ =
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext a b
    rw [Matrix.sum_apply]
    have : ∀ u : Fin d, (ketbra (Pi.single u (1 : ℂ)) (e i) * (ketbra (Pi.single u (1 : ℂ)) (e i))ᴴ) a b =
        (Pi.single u (1 : ℂ) : Fin d → ℂ) a * star ((Pi.single u (1 : ℂ) : Fin d → ℂ) b) := by
      intro u
      rw [Matrix.mul_apply]
      simp only [ketbra, Matrix.conjTranspose_apply]
      rw [Finset.sum_congr rfl (fun s _ => show _ = (Pi.single u (1 : ℂ) : Fin d → ℂ) a *
          star ((Pi.single u (1 : ℂ) : Fin d → ℂ) b) * (star (e i s) * e i s) by
        simp only [star_mul', star_star]; ring)]
      rw [← Finset.mul_sum, unit_inner _ (he i), mul_one]
    simp_rw [this]
    rw [single_sum, Matrix.one_apply]
  rw [this, siteOp_one]

include he in
lemma Emap_norm (i : Fin n) (Φ : Op n d) : ‖Emap e i Φ‖ ≤ ‖Φ‖ := by
  rw [Emap_kraus]
  exact kraus_le _ (Bk_sum e he i) Φ

include he in
lemma Rmap_norm (i : Fin n) (Φ : Op n d) : ‖Rmap e i Φ‖ ≤ 2 * ‖Φ‖ := by
  unfold Rmap
  have h1 := norm_sub_le Φ (Emap e i Φ)
  have h2 := Emap_norm e he i Φ
  linarith

lemma Emap_zero (i : Fin n) : Emap e i (0 : Op n d) = 0 := by
  ext x y; simp [Emap]

lemma Rmap_zero (i : Fin n) : Rmap e i (0 : Op n d) = 0 := by
  simp [Rmap, Emap_zero]

include he in
lemma foldE_norm (l : List (Fin n)) (init : Op n d) :
    ‖l.foldr (fun i Φ => Emap e i Φ) init‖ ≤ ‖init‖ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact (Emap_norm e he a _).trans ih

include he in
lemma foldR_norm (l : List (Fin n)) (init : Op n d) :
    ‖l.foldr (fun i Φ => Rmap e i Φ) init‖ ≤ 2 ^ l.length * ‖init‖ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    calc ‖Rmap e a (l.foldr (fun i Φ => Rmap e i Φ) init)‖
        ≤ 2 * ‖l.foldr (fun i Φ => Rmap e i Φ) init‖ := Rmap_norm e he a _
      _ ≤ 2 * (2 ^ l.length * ‖init‖) := by linarith
      _ = 2 ^ l.length * 2 * ‖init‖ := by ring

include he in
lemma foldR_P (l : List (Fin n)) (init : Op n d) (i : Fin n) (hi : i ∈ l) :
    Pproj e i * l.foldr (fun j Φ => Rmap e j Φ) init * Pproj e i = 0 := by
  induction l with
  | nil => exact absurd hi (List.not_mem_nil)
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hia : i = a
    · subst hia; exact P_R_P e he i _
    · have hil : i ∈ l := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd h hia
        · exact h
      rw [P_Rj_P e i a hia, ih hil, Rmap_zero]

include he in
lemma reTerm_norm (h : Finset (Fin n) → Op n d) (Z W : Finset (Fin n)) :
    ‖reTerm e h Z W‖ ≤ 2 ^ W.card * ‖h Z‖ := by
  unfold reTerm
  calc _ ≤ 2 ^ (W.sort (· ≤ ·)).length * ‖((Z \ W).sort (· ≤ ·)).foldr (fun i Φ => Emap e i Φ) (h Z)‖ :=
        foldR_norm e he _ _
    _ ≤ 2 ^ (W.sort (· ≤ ·)).length * ‖h Z‖ :=
        mul_le_mul_of_nonneg_left (foldE_norm e he _ _) (by positivity)
    _ = 2 ^ W.card * ‖h Z‖ := by rw [Finset.length_sort]

include he in
lemma reTerm_P (h : Finset (Fin n) → Op n d) (Z W : Finset (Fin n)) (i : Fin n) (hi : i ∈ W) :
    Pproj e i * reTerm e h Z W * Pproj e i = 0 := by
  unfold reTerm
  exact foldR_P e he _ _ i ((Finset.mem_sort _).mpr hi)

end REterms


/-! ### Two-site decomposition bound -/

section Decomp

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

lemma proj_norm_le (P : Op n d) (hP : Pᴴ = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [Matrix.star_eq_conjTranspose, hP, hPP] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg P]

include he in
lemma P_norm (i : Fin n) : ‖Pproj e i‖ ≤ 1 := proj_norm_le _ (P_herm e i) (P_mul e he i)

include he in
lemma PP_norm (i j : Fin n) (hij : i ≠ j) : ‖Pproj e j * Pproj e i‖ ≤ 1 := by
  apply proj_norm_le
  · rw [Matrix.conjTranspose_mul, P_herm, P_herm, PP_comm e i j hij]
  · calc Pproj e j * Pproj e i * (Pproj e j * Pproj e i)
        = Pproj e j * (Pproj e i * Pproj e j) * Pproj e i := by noncomm_ring
      _ = Pproj e j * (Pproj e j * Pproj e i) * Pproj e i := by rw [PP_comm e i j hij]
      _ = (Pproj e j * Pproj e j) * (Pproj e i * Pproj e i) := by noncomm_ring
      _ = Pproj e j * Pproj e i := by rw [P_mul e he, P_mul e he]

include he in
lemma decomp_bound (Y : Op n d) (i i' : Fin n) (hii : i ≠ i')
    (hY : Pproj e i * Y * Pproj e i = 0) (hY' : Pproj e i' * Y * Pproj e i' = 0)
    (ψ φ : EuclideanSpace ℂ (Cfg n d)) :
    ‖inner ℂ ψ (TT Y φ)‖ ≤ ‖Y‖ * (‖TT (Qproj e i * Qproj e i') ψ‖ * ‖φ‖ +
      ‖TT (Qproj e i) ψ‖ * ‖TT (Qproj e i') φ‖ + ‖TT (Qproj e i') ψ‖ * ‖TT (Qproj e i) φ‖ +
      ‖ψ‖ * ‖TT (Qproj e i * Qproj e i') φ‖) := by
  set P := Pproj e i with hP
  set Q := Qproj e i with hQ
  set P' := Pproj e i' with hP'
  set Q' := Qproj e i' with hQ'
  have split : ∀ (A B : Op n d), A + B = 1 → A * Y * A = 0 → Y = B * Y + A * Y * B := by
    intro A B hAB hA
    have e1 : A * Y = A * Y * B := by
      calc A * Y = A * Y * (A + B) := by rw [hAB, mul_one]
        _ = A * Y * A + A * Y * B := by rw [mul_add]
        _ = A * Y * B := by rw [hA, zero_add]
    calc Y = (A + B) * Y := by rw [hAB, one_mul]
      _ = A * Y + B * Y := add_mul _ _ _
      _ = B * Y + A * Y := add_comm _ _
      _ = B * Y + A * Y * B := congrArg (B * Y + ·) e1
  have h1 := split P Q (PQ_add e i) hY
  have h1' := split P' Q' (PQ_add e i') hY'
  have h2 : Q * Y = (Q * Q') * Y + (Q * P') * (Y * Q') := by
    conv_lhs => rw [h1']
    noncomm_ring
  have h3 : P * Y * Q = (P * Q') * (Y * Q) + (P * P') * (Y * (Q' * Q)) := by
    conv_lhs => rw [h1']
    noncomm_ring
  have hid : Y = (Q * Q') * Y + (Q * P') * (Y * Q') + (P * Q') * (Y * Q) +
      (P * P') * (Y * (Q' * Q)) := by
    calc Y = Q * Y + P * Y * Q := h1
      _ = _ := by rw [h2, h3]; abel
  have hQQ : Q' * Q = Q * Q' := (QQ_comm e i i' hii).symm
  have hQP : Q' * P = P * Q' := (PQ_comm e i i' hii).symm
  have hPn : ‖P‖ ≤ 1 := P_norm e he i
  have hP'n : ‖P'‖ ≤ 1 := P_norm e he i'
  have hPPn : ‖P' * P‖ ≤ 1 := PP_norm e he i i' hii
  have hQh : Qᴴ = Q := Q_herm e i
  have hQ'h : Q'ᴴ = Q' := Q_herm e i'
  have hPh : Pᴴ = P := P_herm e i
  have hP'h : P'ᴴ = P' := P_herm e i'
  have hYn := norm_nonneg Y
  -- the four terms
  have t1 : ‖inner ℂ ψ (TT ((Q * Q') * Y) φ)‖ ≤ ‖TT (Q * Q') ψ‖ * (‖Y‖ * ‖φ‖) := by
    rw [inner_mul, Matrix.conjTranspose_mul, hQh, hQ'h, hQQ]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (apply_le _ _) (norm_nonneg _))
  have t2 : ‖inner ℂ ψ (TT ((Q * P') * (Y * Q')) φ)‖ ≤ ‖TT Q ψ‖ * (‖Y‖ * ‖TT Q' φ‖) := by
    rw [inner_mul, Matrix.conjTranspose_mul, hQh, hP'h]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · rw [map_mul, ContinuousLinearMap.mul_apply]
      exact (apply_le _ _).trans (by nlinarith [norm_nonneg (TT Q ψ)])
    · rw [map_mul, ContinuousLinearMap.mul_apply]
      exact apply_le _ _
  have t3 : ‖inner ℂ ψ (TT ((P * Q') * (Y * Q)) φ)‖ ≤ ‖TT Q' ψ‖ * (‖Y‖ * ‖TT Q φ‖) := by
    rw [inner_mul, Matrix.conjTranspose_mul, hQ'h, hPh, hQP]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · rw [map_mul, ContinuousLinearMap.mul_apply]
      exact (apply_le _ _).trans (by nlinarith [norm_nonneg (TT Q' ψ)])
    · rw [map_mul, ContinuousLinearMap.mul_apply]
      exact apply_le _ _
  have t4 : ‖inner ℂ ψ (TT ((P * P') * (Y * (Q' * Q))) φ)‖ ≤ ‖ψ‖ * (‖Y‖ * ‖TT (Q * Q') φ‖) := by
    rw [inner_mul, Matrix.conjTranspose_mul, hPh, hP'h, hQQ]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · exact (apply_le _ _).trans (by nlinarith [norm_nonneg ψ])
    · rw [map_mul, ContinuousLinearMap.mul_apply]
      exact apply_le _ _
  conv_lhs => rw [hid]
  rw [map_add, map_add, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, inner_add_right]
  calc _ ≤ ‖inner ℂ ψ (TT ((Q * Q') * Y) φ)‖ + ‖inner ℂ ψ (TT ((Q * P') * (Y * Q')) φ)‖ +
        ‖inner ℂ ψ (TT ((P * Q') * (Y * Q)) φ)‖ + ‖inner ℂ ψ (TT ((P * P') * (Y * (Q' * Q))) φ)‖ :=
        norm_add₄_le
    _ ≤ _ := by nlinarith [t1, t2, t3, t4]

end Decomp


/-! ### Deviation sums on the range of `Π_{≤z}` -/

section Dev

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

lemma re_inner_sum_ite (p : Finset (Fin n) → Prop) [DecidablePred p] (v : EuclideanSpace ℂ (Cfg n d)) :
    (inner ℂ v (TT (∑ S, if p S then sectorProj e S else 0) v)).re =
      ∑ S, if p S then (inner ℂ v (TT (sectorProj e S) v)).re else 0 := by
  rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  split_ifs
  · rfl
  · simp

include he in
lemma Q_expand (i : Fin n) : Qproj e i = ∑ S, if i ∈ S then sectorProj e S else 0 := by
  calc Qproj e i = Qproj e i * ∑ S, sectorProj e S := by rw [sector_sum, mul_one]
    _ = ∑ S, Qproj e i * sectorProj e S := Finset.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl (fun S _ => Q_sector e he i S)

include he in
lemma QQ_expand (i i' : Fin n) :
    Qproj e i * Qproj e i' = ∑ S, if (i ∈ S ∧ i' ∈ S) then sectorProj e S else 0 := by
  rw [Q_expand e he i', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h1 : i' ∈ S
  · rw [if_pos h1, Q_sector e he]
    by_cases h2 : i ∈ S
    · rw [if_pos h2, if_pos ⟨h2, h1⟩]
    · rw [if_neg h2, if_neg (fun h => h2 h.1)]
  · rw [if_neg h1, mul_zero, if_neg (fun h => h1 h.2)]

include he in
lemma sector_piLe (S : Finset (Fin n)) (z : ℝ) :
    sectorProj e S * piLe e z = if (S.card : ℝ) ≤ z then sectorProj e S else 0 := by
  unfold piLe
  rw [Finset.mul_sum]
  split_ifs with hS
  · rw [Finset.sum_eq_single S]
    · exact sector_mul_self e he S
    · intro T _ hT
      exact sector_mul_ne e he S T (Ne.symm hT)
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩ :
        S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ z)) h
  · apply Finset.sum_eq_zero
    intro T hT
    have hT' := (Finset.mem_filter.mp hT).2
    have : S ≠ T := by rintro rfl; exact hS hT'
    exact sector_mul_ne e he S T this

include he in
lemma w_zero (z : ℝ) (v : EuclideanSpace ℂ (Cfg n d)) (hv : TT (piLe e z) v = v)
    (S : Finset (Fin n)) (hS : z < (S.card : ℝ)) : TT (sectorProj e S) v = 0 := by
  rw [← hv, ← ContinuousLinearMap.mul_apply, ← map_mul, sector_piLe e he, if_neg (not_le.mpr hS),
    map_zero, ContinuousLinearMap.zero_apply]

lemma w_eq (S : Finset (Fin n)) (he' : ∀ i, vnorm (e i) = 1) (v : EuclideanSpace ℂ (Cfg n d)) :
    (inner ℂ v (TT (sectorProj e S) v)).re = ‖TT (sectorProj e S) v‖ ^ 2 :=
  (norm_sq_proj _ (sector_herm e S) (sector_mul_self e he' S) v).symm

include he in
lemma dev1 (z : ℝ) (hz : 0 ≤ z) (v : EuclideanSpace ℂ (Cfg n d)) (hv : TT (piLe e z) v = v) :
    ∑ i, ‖TT (Qproj e i) v‖ ^ 2 ≤ z * ‖v‖ ^ 2 := by
  set w : Finset (Fin n) → ℝ := fun S => ‖TT (sectorProj e S) v‖ ^ 2 with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S => by positivity
  have hsum : ∑ S, w S = ‖v‖ ^ 2 := by
    have h := re_inner_sum_ite e (fun _ => True) v
    simp only [if_true] at h
    rw [sector_sum, map_one, ContinuousLinearMap.one_apply, re_inner_self] at h
    rw [h]
    exact Finset.sum_congr rfl (fun S _ => (w_eq e S he v).symm)
  have hQ : ∀ i, ‖TT (Qproj e i) v‖ ^ 2 = ∑ S, if i ∈ S then w S else 0 := by
    intro i
    rw [norm_sq_proj _ (Q_herm e i) (Q_mul e he i), Q_expand e he i, re_inner_sum_ite]
    exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> simp [w_eq e S he v, hw])
  simp_rw [hQ]
  rw [Finset.sum_comm]
  have : ∀ S : Finset (Fin n), ∑ i, (if i ∈ S then w S else 0) ≤ z * w S := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    by_cases hS : (S.card : ℝ) ≤ z
    · exact mul_le_mul_of_nonneg_right hS (hw0 S)
    · push Not at hS
      have : w S = 0 := by simp [hw, w_zero e he z v hv S hS]
      rw [this]; simp
  calc ∑ S, ∑ i, (if i ∈ S then w S else 0) ≤ ∑ S, z * w S := Finset.sum_le_sum (fun S _ => this S)
    _ = z * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, hsum]

include he in
lemma dev2 (z : ℝ) (hz : 0 ≤ z) (v : EuclideanSpace ℂ (Cfg n d)) (hv : TT (piLe e z) v = v) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖TT (Qproj e p.1 * Qproj e p.2) v‖ ^ 2 ≤
      z ^ 2 * ‖v‖ ^ 2 := by
  set w : Finset (Fin n) → ℝ := fun S => ‖TT (sectorProj e S) v‖ ^ 2 with hw
  have hw0 : ∀ S, 0 ≤ w S := fun S => by positivity
  have hsum : ∑ S, w S = ‖v‖ ^ 2 := by
    have h := re_inner_sum_ite e (fun _ => True) v
    simp only [if_true] at h
    rw [sector_sum, map_one, ContinuousLinearMap.one_apply, re_inner_self] at h
    rw [h]
    exact Finset.sum_congr rfl (fun S _ => (w_eq e S he v).symm)
  have hQQ : ∀ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ‖TT (Qproj e p.1 * Qproj e p.2) v‖ ^ 2 = ∑ S, if (p.1 ∈ S ∧ p.2 ∈ S) then w S else 0 := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hherm : (Qproj e p.1 * Qproj e p.2)ᴴ = Qproj e p.1 * Qproj e p.2 := by
      rw [Matrix.conjTranspose_mul, Q_herm, Q_herm, QQ_comm e p.1 p.2 hne]
    have hidem : Qproj e p.1 * Qproj e p.2 * (Qproj e p.1 * Qproj e p.2) =
        Qproj e p.1 * Qproj e p.2 := by
      calc Qproj e p.1 * Qproj e p.2 * (Qproj e p.1 * Qproj e p.2)
          = Qproj e p.1 * (Qproj e p.2 * Qproj e p.1) * Qproj e p.2 := by noncomm_ring
        _ = Qproj e p.1 * (Qproj e p.1 * Qproj e p.2) * Qproj e p.2 := by
            rw [QQ_comm e p.2 p.1 (Ne.symm hne)]
        _ = (Qproj e p.1 * Qproj e p.1) * (Qproj e p.2 * Qproj e p.2) := by noncomm_ring
        _ = _ := by rw [Q_mul e he, Q_mul e he]
    rw [norm_sq_proj _ hherm hidem, QQ_expand e he, re_inner_sum_ite]
    exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> simp [w_eq e S he v, hw])
  rw [Finset.sum_congr rfl hQQ]
  have hle : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      (∑ S, if (p.1 ∈ S ∧ p.2 ∈ S) then w S else 0) ≤
      ∑ p : Fin n × Fin n, (∑ S, if (p.1 ∈ S ∧ p.2 ∈ S) then w S else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro p _ _
    exact Finset.sum_nonneg (fun S _ => by split_ifs <;> simp [hw0 S])
  refine hle.trans ?_
  rw [Finset.sum_comm]
  have : ∀ S : Finset (Fin n), ∑ p : Fin n × Fin n, (if (p.1 ∈ S ∧ p.2 ∈ S) then w S else 0) ≤
      z ^ 2 * w S := by
    intro S
    have hc : ∑ p : Fin n × Fin n, (if (p.1 ∈ S ∧ p.2 ∈ S) then w S else 0) =
        ((S.card : ℝ) ^ 2) * w S := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∈ S) = S ×ˢ S := by
        ext p; simp
      rw [this, Finset.card_product]
      push_cast; ring
    rw [hc]
    by_cases hS : (S.card : ℝ) ≤ z
    · apply mul_le_mul_of_nonneg_right _ (hw0 S)
      exact pow_le_pow_left₀ (by positivity) hS 2
    · push Not at hS
      have : w S = 0 := by simp [hw, w_zero e he z v hv S hS]
      rw [this]; simp
  calc ∑ S, ∑ p : Fin n × Fin n, (if (p.1 ∈ S ∧ p.2 ∈ S) then w S else 0) ≤ ∑ S, z ^ 2 * w S :=
        Finset.sum_le_sum (fun S _ => this S)
    _ = z ^ 2 * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, hsum]

end Dev


/-! ### Assembly -/

section Final

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

lemma piLe_herm (z : ℝ) : (piLe e z)ᴴ = piLe e z := by
  unfold piLe
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl (fun S _ => sector_herm e S)

include he in
lemma piLe_idem (z : ℝ) : piLe e z * piLe e z = piLe e z := by
  calc piLe e z * piLe e z = (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ z),
        sectorProj e S) * piLe e z := rfl
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ z),
        sectorProj e S * piLe e z := Finset.sum_mul _ _ _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => (S.card : ℝ) ≤ z), sectorProj e S :=
        Finset.sum_congr rfl (fun S hS => by rw [sector_piLe e he, if_pos (Finset.mem_filter.mp hS).2])
    _ = piLe e z := rfl

/-- The pair functional `τ`. -/
def tau (ψ φ : EuclideanSpace ℂ (Cfg n d)) (p : Fin n × Fin n) : ℝ :=
  ‖TT (Qproj e p.1 * Qproj e p.2) ψ‖ * ‖φ‖ + ‖TT (Qproj e p.1) ψ‖ * ‖TT (Qproj e p.2) φ‖ +
    ‖TT (Qproj e p.2) ψ‖ * ‖TT (Qproj e p.1) φ‖ + ‖ψ‖ * ‖TT (Qproj e p.1 * Qproj e p.2) φ‖

lemma tau_nonneg (ψ φ : EuclideanSpace ℂ (Cfg n d)) (p : Fin n × Fin n) : 0 ≤ tau e ψ φ p := by
  unfold tau; positivity

lemma cs_one (s : Finset (Fin n × Fin n)) (a : Fin n × Fin n → ℝ) (ha : ∀ p, 0 ≤ a p) (B : ℝ)
    (hB : ∑ p ∈ s, a p ^ 2 ≤ B ^ 2) (hB0 : 0 ≤ B) :
    ∑ p ∈ s, a p ≤ Real.sqrt (s.card) * B := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt s (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [← Real.sqrt_sq hB0]
  exact Real.sqrt_le_sqrt hB

lemma sum_norm_le (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (B : ℝ) (hB : ∑ i, a i ^ 2 ≤ B) :
    ∑ i, a i ≤ Real.sqrt (n * B) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fin] at h
  refine h.trans ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))

include he in
lemma tau_sum (z : ℝ) (hz : 0 ≤ z) (ψ φ : EuclideanSpace ℂ (Cfg n d))
    (hψ : TT (piLe e z) ψ = ψ) (hφ : TT (piLe e z) φ = φ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, tau e ψ φ p ≤ 4 * n * z * ‖ψ‖ * ‖φ‖ := by
  have hcard : Real.sqrt ((Finset.univ : Finset (Fin n)).offDiag.card) ≤ n := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [show (n : ℝ) = Real.sqrt ((n : ℝ) ^ 2) by rw [Real.sqrt_sq (Nat.cast_nonneg _)]]
    apply Real.sqrt_le_sqrt
    have : n * n - n ≤ n * n := Nat.sub_le _ _
    calc ((n * n - n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
      _ = (n : ℝ) ^ 2 := by push_cast; ring
  -- first and last terms
  have hA : ∀ v : EuclideanSpace ℂ (Cfg n d), TT (piLe e z) v = v →
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖TT (Qproj e p.1 * Qproj e p.2) v‖ ≤
        n * (z * ‖v‖) := by
    intro v hv
    have h2 := dev2 e he z hz v hv
    have := cs_one _ (fun p => ‖TT (Qproj e p.1 * Qproj e p.2) v‖) (fun p => norm_nonneg _)
      (z * ‖v‖) (by rw [mul_pow]; exact h2) (by positivity)
    exact this.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
  -- mixed terms
  have hB : ∀ v : EuclideanSpace ℂ (Cfg n d), TT (piLe e z) v = v →
      ∑ i, ‖TT (Qproj e i) v‖ ≤ Real.sqrt (n * (z * ‖v‖ ^ 2)) := by
    intro v hv
    exact sum_norm_le _ (fun i => norm_nonneg _) _ (dev1 e he z hz v hv)
  have hmix : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ‖TT (Qproj e p.1) ψ‖ * ‖TT (Qproj e p.2) φ‖ ≤ n * z * ‖ψ‖ * ‖φ‖ := by
    calc ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖TT (Qproj e p.1) ψ‖ * ‖TT (Qproj e p.2) φ‖
        ≤ ∑ p : Fin n × Fin n, ‖TT (Qproj e p.1) ψ‖ * ‖TT (Qproj e p.2) φ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
      _ = (∑ i, ‖TT (Qproj e i) ψ‖) * (∑ j, ‖TT (Qproj e j) φ‖) := by
          rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
      _ ≤ Real.sqrt (n * (z * ‖ψ‖ ^ 2)) * Real.sqrt (n * (z * ‖φ‖ ^ 2)) :=
          mul_le_mul (hB ψ hψ) (hB φ hφ) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
            (Real.sqrt_nonneg _)
      _ = n * z * ‖ψ‖ * ‖φ‖ := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [show (n : ℝ) * (z * ‖ψ‖ ^ 2) * (n * (z * ‖φ‖ ^ 2)) = (n * z * ‖ψ‖ * ‖φ‖) ^ 2 by ring]
          exact Real.sqrt_sq (by positivity)
  have hmix' : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
      ‖TT (Qproj e p.2) ψ‖ * ‖TT (Qproj e p.1) φ‖ ≤ n * z * ‖ψ‖ * ‖φ‖ := by
    calc ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ‖TT (Qproj e p.2) ψ‖ * ‖TT (Qproj e p.1) φ‖
        ≤ ∑ p : Fin n × Fin n, ‖TT (Qproj e p.2) ψ‖ * ‖TT (Qproj e p.1) φ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
      _ = (∑ i, ‖TT (Qproj e i) ψ‖) * (∑ j, ‖TT (Qproj e j) φ‖) := by
          rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
      _ ≤ Real.sqrt (n * (z * ‖ψ‖ ^ 2)) * Real.sqrt (n * (z * ‖φ‖ ^ 2)) :=
          mul_le_mul (hB ψ hψ) (hB φ hφ) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
            (Real.sqrt_nonneg _)
      _ = n * z * ‖ψ‖ * ‖φ‖ := by
          rw [← Real.sqrt_mul (by positivity)]
          rw [show (n : ℝ) * (z * ‖ψ‖ ^ 2) * (n * (z * ‖φ‖ ^ 2)) = (n * z * ‖ψ‖ * ‖φ‖) ^ 2 by ring]
          exact Real.sqrt_sq (by positivity)
  have h1 := hA ψ hψ
  have h4 := hA φ hφ
  unfold tau
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  have hφn := norm_nonneg φ
  have hψn := norm_nonneg ψ
  nlinarith [mul_le_mul_of_nonneg_right h1 hφn, mul_le_mul_of_nonneg_left h4 hψn]

end Final


/-! ### The main estimate -/

section Main

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

lemma main_est {k : ℕ} (g1 : ℝ) (h : Finset (Fin n) → Op n d) (hloc : IsKLocalFamily k h)
    (hkac2 : ∀ i i' : Fin n, i ≠ i' →
      ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ i' ∈ Z), ‖h Z‖ ≤ g1 / n)
    (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (ψ φ : EuclideanSpace ℂ (Cfg n d)) :
    ‖inner ℂ ψ (TT (reMulti e h) φ)‖ ≤
      3 ^ k * (g1 / n) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, tau e ψ φ p := by
  set σ : Finset (Fin n) → ℝ := fun Z => ∑ p ∈ Z.offDiag, tau e ψ φ p with hσ
  have hσ0 : ∀ Z, 0 ≤ σ Z := fun Z => Finset.sum_nonneg (fun p _ => tau_nonneg e ψ φ p)
  -- bound for a single RE term
  have hterm : ∀ Z, ∀ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card),
      ‖inner ℂ ψ (TT (reTerm e h Z W) φ)‖ ≤ 2 ^ W.card * ‖h Z‖ * σ Z := by
    intro Z W hW
    obtain ⟨hWZ, hW2⟩ := Finset.mem_filter.mp hW
    have hWZ' := Finset.mem_powerset.mp hWZ
    have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    set i := W.min' hWne with hi
    have hiW : i ∈ W := Finset.min'_mem _ _
    have hne2 : (W.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hiW]; omega
    set i' := (W.erase i).min' hne2 with hi'
    have hi'W' : i' ∈ W.erase i := Finset.min'_mem _ _
    have hi'W : i' ∈ W := Finset.mem_of_mem_erase hi'W'
    have hii : i ≠ i' := fun h => (Finset.ne_of_mem_erase hi'W') h.symm
    have hdec := decomp_bound e he (reTerm e h Z W) i i' hii (reTerm_P e he h Z W i hiW)
      (reTerm_P e he h Z W i' hi'W) ψ φ
    have hnorm := reTerm_norm e he h Z W
    have hpair : tau e ψ φ (i, i') ≤ σ Z := by
      apply Finset.single_le_sum (fun p _ => tau_nonneg e ψ φ p)
      exact Finset.mem_offDiag.mpr ⟨hWZ' hiW, hWZ' hi'W, hii⟩
    have htau : ‖inner ℂ ψ (TT (reTerm e h Z W) φ)‖ ≤ ‖reTerm e h Z W‖ * tau e ψ φ (i, i') := by
      simpa [tau] using hdec
    calc ‖inner ℂ ψ (TT (reTerm e h Z W) φ)‖ ≤ ‖reTerm e h Z W‖ * tau e ψ φ (i, i') := htau
      _ ≤ (2 ^ W.card * ‖h Z‖) * σ Z :=
          mul_le_mul hnorm hpair (tau_nonneg e ψ φ _) (by positivity)
  -- sum over `W`
  have hZ : ∀ Z, ‖∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), inner ℂ ψ (TT (reTerm e h Z W) φ)‖ ≤
      3 ^ k * ‖h Z‖ * σ Z := by
    intro Z
    by_cases hk : k < Z.card
    · have h0 : h Z = 0 := (hloc Z).2.2 hk
      have : ∀ W, reTerm e h Z W = 0 := by
        intro W
        have := reTerm_norm e he h Z W
        rw [h0, norm_zero, mul_zero] at this
        exact norm_le_zero_iff.mp this
      simp [this, h0]
    · push Not at hk
      calc ‖∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), inner ℂ ψ (TT (reTerm e h Z W) φ)‖
          ≤ ∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), ‖inner ℂ ψ (TT (reTerm e h Z W) φ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), 2 ^ W.card * ‖h Z‖ * σ Z :=
            Finset.sum_le_sum (fun W hW => hterm Z W hW)
        _ ≤ ∑ W ∈ Z.powerset, 2 ^ W.card * ‖h Z‖ * σ Z :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun W _ _ => by have := hσ0 Z; positivity)
        _ = (∑ W ∈ Z.powerset, (2 : ℝ) ^ W.card) * ‖h Z‖ * σ Z := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = 3 ^ Z.card * ‖h Z‖ * σ Z := by
            congr 2
            have := Finset.sum_pow_mul_eq_add_pow (2 : ℝ) 1 Z
            simp only [one_pow, mul_one] at this
            rw [this]; norm_num
        _ ≤ 3 ^ k * ‖h Z‖ * σ Z := by
            have := hσ0 Z
            have h3 : (3 : ℝ) ^ Z.card ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
            have := norm_nonneg (h Z)
            nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg (norm_nonneg (h Z)) (hσ0 Z))]
  -- sum over `Z`
  unfold reMulti
  rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum]
  have hexp : ∀ Z : Finset (Fin n), inner ℂ ψ (TT (∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card),
      reTerm e h Z W) φ) = ∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card),
        inner ℂ ψ (TT (reTerm e h Z W) φ) := by
    intro Z
    rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum]
  simp_rw [hexp]
  calc ‖∑ Z, ∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), inner ℂ ψ (TT (reTerm e h Z W) φ)‖
      ≤ ∑ Z, ‖∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), inner ℂ ψ (TT (reTerm e h Z W) φ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ Z, 3 ^ k * ‖h Z‖ * σ Z := Finset.sum_le_sum (fun Z _ => hZ Z)
    _ = 3 ^ k * ∑ Z, ∑ p ∈ Z.offDiag, ‖h Z‖ * tau e ψ φ p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun Z _ => ?_)
        simp only [hσ]
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ = 3 ^ k * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => p.1 ∈ Z ∧ p.2 ∈ Z), ‖h Z‖ * tau e ψ φ p := by
        congr 1
        apply Finset.sum_comm'
        intro Z p
        simp only [Finset.mem_univ, true_and, Finset.mem_offDiag, Finset.mem_filter]
        tauto
    _ ≤ 3 ^ k * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (g1 / n) * tau e ψ φ p := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hkac2 p.1 p.2 hne) (tau_nonneg e ψ φ p)
    _ = 3 ^ k * (g1 / n) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, tau e ψ φ p := by
        rw [← Finset.mul_sum, mul_assoc]

end Main


/-! ### Lemma 3: site-`i` partial matrix elements -/

section L3

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

/-- Splitting a configuration into the value at site `i` and the rest. -/
def splitEquiv (i : Fin n) : Fin d × ({j : Fin n // j ≠ i} → Fin d) ≃ Cfg n d where
  toFun p := glue1 i p.1 p.2
  invFun x := (x i, fun j => x j.1)
  left_inv p := by
    rcases p with ⟨s, b⟩
    simp only [glue1, dite_true, Prod.mk.injEq, true_and]
    funext j
    rw [dif_neg j.2]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst h; simp [glue1]
    · simp [glue1, h]

lemma sum_cfg (i : Fin n) (F : Cfg n d → ℂ) :
    ∑ x, F x = ∑ s : Fin d, ∑ b : {j : Fin n // j ≠ i} → Fin d, F (glue1 i s b) := by
  rw [← (splitEquiv i).sum_comp, Fintype.sum_prod_type]
  rfl

lemma sum_cfg_r (i : Fin n) (F : Cfg n d → ℝ) :
    ∑ x, F x = ∑ s : Fin d, ∑ b : {j : Fin n // j ≠ i} → Fin d, F (glue1 i s b) := by
  rw [← (splitEquiv i).sum_comp, Fintype.sum_prod_type]
  rfl

lemma glue1_self (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) :
    glue1 i s b i = s := by simp [glue1]

lemma glue1_ne (i : Fin n) (s : Fin d) (b : {j : Fin n // j ≠ i} → Fin d) (j : Fin n)
    (h : j ≠ i) : glue1 i s b j = b ⟨j, h⟩ := by simp [glue1, h]

lemma siteOp_glue (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (s t : Fin d)
    (b b' : {j : Fin n // j ≠ i} → Fin d) :
    siteOp i u (glue1 i s b) (glue1 i t b') = if b = b' then u s t else 0 := by
  unfold siteOp
  by_cases hb : b = b'
  · subst hb
    rw [if_pos, if_pos rfl, glue1_self, glue1_self]
    intro j hj
    rw [glue1_ne i s b j hj, glue1_ne i t b j hj]
  · rw [if_neg, if_neg hb]
    intro hall
    apply hb
    funext j
    have := hall j.1 j.2
    rwa [glue1_ne i s b j.1 j.2, glue1_ne i t b' j.1 j.2] at this

lemma siteOp_mulVec (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) (s : Fin d)
    (b : {j : Fin n // j ≠ i} → Fin d) :
    (siteOp i u *ᵥ Ω) (glue1 i s b) = ∑ t, u s t * Ω (glue1 i t b) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_cfg i]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Finset.sum_eq_single b]
  · rw [siteOp_glue, if_pos rfl]
  · intro b' _ hb'
    rw [siteOp_glue, if_neg (Ne.symm hb'), zero_mul]
  · intro h; exact absurd (Finset.mem_univ b) h

lemma inner_siteOp (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) (Ω : Vec n d) :
    FullyConnectedAreaLaw.inner Ω (siteOp i u *ᵥ Ω) = (u * siteState Ω i).trace := by
  unfold FullyConnectedAreaLaw.inner
  rw [sum_cfg i]
  simp only [siteOp_mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, siteState,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

/-! Conversions between `Vec` and `EuclideanSpace`. -/

lemma TT_toLp (X : Op n d) (v : Vec n d) : TT X (WithLp.toLp 2 v) = WithLp.toLp 2 (X *ᵥ v) := rfl

lemma inner_toLp (u v : Vec n d) :
    inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = FullyConnectedAreaLaw.inner u v := by
  simp [PiLp.inner_apply, FullyConnectedAreaLaw.inner, mul_comm]

lemma norm_toLp (v : Vec n d) : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Cfg n d))‖ = vnorm v := by
  rw [EuclideanSpace.norm_eq]
  unfold vnorm
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Complex.sq_norm]

/-- Generic bilinear bound for square matrices. -/
lemma bil_le_gen {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ ψ φ : EuclideanSpace ℂ ι,
      ‖inner ℂ ψ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X φ)‖ ≤ C * ‖ψ‖ * ‖φ‖) :
    opNorm X ≤ C := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun φ => ?_)
  set A := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) X
  by_cases h0 : A φ = 0
  · rw [h0, norm_zero]; positivity
  have hpos : 0 < ‖A φ‖ := norm_pos_iff.mpr h0
  have h1 := h (A φ) φ
  have h2 : ‖inner ℂ (A φ) (A φ)‖ = ‖A φ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [h2] at h1
  have : ‖A φ‖ * ‖A φ‖ ≤ ‖A φ‖ * (C * ‖φ‖) := by nlinarith
  exact le_of_mul_le_mul_left this hpos

end L3


/-! ### Lemma 3 core -/

section L3core

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

lemma trace_Ploc (e : Fin d → ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (Ploc e * ρ).trace = expect ρ e := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Ploc, ketbra, expect,
    FullyConnectedAreaLaw.inner, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
  ring

lemma siteOp_smul (i : Fin n) (c : ℂ) (u : Matrix (Fin d) (Fin d) ℂ) :
    (siteOp i (c • u) : Op n d) = c • siteOp i u := by
  ext x y
  simp only [siteOp, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `‖Q_j Ω‖² = tr ρ_j − ⟨e_j, ρ_j e_j⟩`. -/
lemma Q_Omega_sq (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (j : Fin n) (Ω : Vec n d) :
    ‖TT (Qproj e j) (WithLp.toLp 2 Ω)‖ ^ 2 =
      (siteState Ω j).trace.re - (expect (siteState Ω j) (e j)).re := by
  rw [norm_sq_proj _ (Q_herm e j) (Q_mul e he j), TT_toLp, inner_toLp]
  unfold Qproj
  rw [inner_siteOp, Qloc, sub_mul, one_mul, Matrix.trace_sub, trace_Ploc, Complex.sub_re]

/-- `‖P_i Ω‖² = ⟨e_i, ρ_i e_i⟩`. -/
lemma P_Omega_sq (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (i : Fin n) (Ω : Vec n d) :
    ‖TT (Pproj e i) (WithLp.toLp 2 Ω)‖ ^ 2 = (expect (siteState Ω i) (e i)).re := by
  rw [norm_sq_proj _ (P_herm e i) (P_mul e he i), TT_toLp, inner_toLp]
  unfold Pproj
  rw [inner_siteOp, trace_Ploc]

/-- The operator `A_a = |a⟩⟨e_i|` on site `i`. -/
def Aop (e : Fin n → Fin d → ℂ) (i : Fin n) (a : Fin d → ℂ) : Op n d := siteOp i (ketbra a (e i))

lemma Aop_star (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (i : Fin n) (a : Fin d → ℂ) :
    (Aop e i a)ᴴ * Aop e i a = ((∑ s, star (a s) * a s : ℂ)) • Pproj e i := by
  unfold Aop Pproj
  rw [siteOp_conjTranspose, siteOp_mul, ← siteOp_smul]
  congr 1
  ext s t
  simp only [Matrix.mul_apply, ketbra, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
    Ploc, star_mul', star_star]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring

lemma Aop_norm_le (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (i : Fin n)
    (a : EuclideanSpace ℂ (Fin d)) (w : EuclideanSpace ℂ (Cfg n d)) :
    ‖TT (Aop e i (WithLp.ofLp a)) w‖ ≤ ‖a‖ * ‖w‖ := by
  have hsq : ‖TT (Aop e i (WithLp.ofLp a)) w‖ ^ 2 = ‖a‖ ^ 2 * ‖TT (Pproj e i) w‖ ^ 2 := by
    have h1 := inner_mul (Aop e i (WithLp.ofLp a))ᴴ (Aop e i (WithLp.ofLp a)) w w
    rw [Matrix.conjTranspose_conjTranspose] at h1
    have ha : (∑ s, star ((WithLp.ofLp a) s) * (WithLp.ofLp a) s : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
      push_cast
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Complex.conj_mul', starRingEnd_apply]
    rw [← re_inner_self, ← h1, Aop_star e he, map_smul, ContinuousLinearMap.smul_apply,
      inner_smul_right, ha, Complex.re_ofReal_mul, ← norm_sq_proj _ (P_herm e i) (P_mul e he i)]
  have hP : ‖TT (Pproj e i) w‖ ≤ ‖w‖ :=
    (apply_le _ _).trans (by nlinarith [P_norm e he i, norm_nonneg w])
  have h2 : ‖TT (Aop e i (WithLp.ofLp a)) w‖ ^ 2 ≤ (‖a‖ * ‖w‖) ^ 2 := by
    rw [hsq, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hP 2) (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h2

lemma Aop_sq (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (i : Fin n)
    (a : EuclideanSpace ℂ (Fin d)) (w : EuclideanSpace ℂ (Cfg n d)) :
    ‖TT (Aop e i (WithLp.ofLp a)) w‖ ^ 2 = ‖a‖ ^ 2 * ‖TT (Pproj e i) w‖ ^ 2 := by
  have h1 := inner_mul (Aop e i (WithLp.ofLp a))ᴴ (Aop e i (WithLp.ofLp a)) w w
  rw [Matrix.conjTranspose_conjTranspose] at h1
  have ha : (∑ s, star ((WithLp.ofLp a) s) * (WithLp.ofLp a) s : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
    push_cast
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Complex.conj_mul', starRingEnd_apply]
  rw [← re_inner_self, ← h1, Aop_star e he, map_smul, ContinuousLinearMap.smul_apply,
    inner_smul_right, ha, Complex.re_ofReal_mul, ← norm_sq_proj _ (P_herm e i) (P_mul e he i)]

lemma inner_toLp_gen {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 v) = FullyConnectedAreaLaw.inner u v := by
  simp [PiLp.inner_apply, FullyConnectedAreaLaw.inner, mul_comm]

lemma cond_inner (X : Op n d) (i : Fin n) (ϕ : ({j : Fin n // j ≠ i} → Fin d) → ℂ)
    (a c : Fin d → ℂ) (u v : Vec n d) (hu : ∀ s b, u (glue1 i s b) = a s * ϕ b)
    (hv : ∀ t b', v (glue1 i t b') = c t * ϕ b') :
    FullyConnectedAreaLaw.inner a (condElem X i ϕ *ᵥ c) = FullyConnectedAreaLaw.inner u (X *ᵥ v) := by
  unfold FullyConnectedAreaLaw.inner
  rw [sum_cfg i (fun x => star (u x) * (X *ᵥ v) x)]
  simp only [Matrix.mulVec, dotProduct, condElem]
  simp only [hu]
  have hX : ∀ x : Cfg n d, ∑ y, X x y * v y = ∑ t : Fin d, ∑ b' : {j : Fin n // j ≠ i} → Fin d,
      X x (glue1 i t b') * (c t * ϕ b') := by
    intro x
    rw [sum_cfg i (fun y => X x y * v y)]
    simp only [hv]
  simp only [hX]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Finset.sum_congr rfl (fun t _ => ?_)
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  rw [star_mul']
  ring

lemma one_site (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (Y : Op n d) (j : Fin n)
    (hY : Pproj e j * Y * Pproj e j = 0) (u v : EuclideanSpace ℂ (Cfg n d)) :
    ‖inner ℂ u (TT Y v)‖ ≤ ‖Y‖ * (‖TT (Qproj e j) u‖ * ‖v‖ + ‖u‖ * ‖TT (Qproj e j) v‖) := by
  set P := Pproj e j
  set Q := Qproj e j
  have e1 : P * Y = P * Y * Q := by
    calc P * Y = P * Y * (P + Q) := by rw [PQ_add e j, mul_one]
      _ = P * Y * P + P * Y * Q := by rw [mul_add]
      _ = P * Y * Q := by rw [hY, zero_add]
  have hid : Y = Q * Y + P * (Y * Q) := by
    calc Y = (P + Q) * Y := by rw [PQ_add e j, one_mul]
      _ = P * Y + Q * Y := add_mul _ _ _
      _ = Q * Y + P * (Y * Q) := by rw [e1, mul_assoc]; abel
  have hPn : ‖P‖ ≤ 1 := P_norm e he j
  conv_lhs => rw [hid]
  rw [map_add, ContinuousLinearMap.add_apply, inner_add_right, inner_mul, inner_mul, Q_herm,
    P_herm]
  have t1 : ‖inner ℂ (TT Q u) (TT Y v)‖ ≤ ‖TT Q u‖ * (‖Y‖ * ‖v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (apply_le _ _) (norm_nonneg _))
  have t2 : ‖inner ℂ (TT P u) (TT (Y * Q) v)‖ ≤ ‖u‖ * (‖Y‖ * ‖TT Q v‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · exact (apply_le _ _).trans (by nlinarith [norm_nonneg u])
    · rw [map_mul, ContinuousLinearMap.mul_apply]; exact apply_le _ _
  calc _ ≤ ‖inner ℂ (TT Q u) (TT Y v)‖ + ‖inner ℂ (TT P u) (TT (Y * Q) v)‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith [t1, t2]

end L3core


section Supp

lemma supp_mul_apply (X Y : Op n d) (Z Z' : Finset (Fin n)) (hZ : Disjoint Z Z')
    (oX : Matrix (↥Z → Fin d) (↥Z → Fin d) ℂ) (oY : Matrix (↥Z' → Fin d) (↥Z' → Fin d) ℂ)
    (hX : ∀ x y : Cfg n d, X x y = if (∀ i, i ∉ Z → x i = y i) then
      oX (fun i => x i) (fun i => y i) else 0)
    (hY : ∀ x y : Cfg n d, Y x y = if (∀ i, i ∉ Z' → x i = y i) then
      oY (fun i => x i) (fun i => y i) else 0)
    (x y : Cfg n d) :
    (X * Y) x y = if (∀ i, i ∉ Z → i ∉ Z' → x i = y i) then
      oX (fun i => x i) (fun i => y i) * oY (fun i => x i) (fun i => y i) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hxy : ∀ i, i ∉ Z → i ∉ Z' → x i = y i
  · rw [if_pos hxy]
    set w : Cfg n d := fun i => if i ∈ Z then y i else x i with hw
    have hw1 : ∀ i, i ∉ Z → x i = w i := by
      intro i hi; simp [hw, hi]
    have hw2 : ∀ i, i ∉ Z' → w i = y i := by
      intro i hi
      by_cases hiZ : i ∈ Z
      · simp [hw, hiZ]
      · simp only [hw, hiZ, if_false]; exact hxy i hiZ hi
    rw [Finset.sum_eq_single w]
    · rw [hX, hY, if_pos hw1, if_pos hw2]
      congr 1
      · congr 1
        funext i
        simp [hw, i.2]
      · congr 1
        funext i
        have : (i : Fin n) ∉ Z := fun h => Finset.disjoint_left.mp hZ h i.2
        simp [hw, this]
    · intro v _ hv
      rw [hX, hY]
      by_cases h1 : ∀ i, i ∉ Z → x i = v i
      · by_cases h2 : ∀ i, i ∉ Z' → v i = y i
        · exfalso
          apply hv
          funext i
          by_cases hi : i ∈ Z
          · have hi' : i ∉ Z' := fun h => Finset.disjoint_left.mp hZ hi h
            rw [h2 i hi', ← hw2 i hi']
          · rw [← h1 i hi, hw1 i hi]
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]
    apply Finset.sum_eq_zero
    intro v _
    push Not at hxy
    obtain ⟨i, hiZ, hiZ', hne⟩ := hxy
    rw [hX, hY]
    by_cases h1 : ∀ j, j ∉ Z → x j = v j
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2
      exact hne ((h1 i hiZ).trans (h2 i hiZ'))
    · rw [if_neg h1, zero_mul]

/-- Operators supported on disjoint sets commute. -/
lemma supp_commute (X Y : Op n d) (Z Z' : Finset (Fin n)) (hX : IsSupportedOn X Z)
    (hY : IsSupportedOn Y Z') (hZ : Disjoint Z Z') : X * Y = Y * X := by
  obtain ⟨oX, hoX⟩ := hX
  obtain ⟨oY, hoY⟩ := hY
  ext x y
  rw [supp_mul_apply X Y Z Z' hZ oX oY hoX hoY, supp_mul_apply Y X Z' Z hZ.symm oY oX hoY hoX]
  have hc : (∀ i, i ∉ Z → i ∉ Z' → x i = y i) ↔ (∀ i, i ∉ Z' → i ∉ Z → x i = y i) :=
    ⟨fun h i a b => h i b a, fun h i a b => h i b a⟩
  by_cases h : ∀ i, i ∉ Z → i ∉ Z' → x i = y i
  · rw [if_pos h, if_pos (hc.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]


end Supp


/-! ### Supports -/

section Support

lemma supp_mono (X : Op n d) (S T : Finset (Fin n)) (hST : S ⊆ T) (hX : IsSupportedOn X S) :
    IsSupportedOn X T := by
  obtain ⟨oS, hoS⟩ := hX
  refine ⟨fun a b => if (∀ l : ↥T, l.1 ∉ S → a l = b l) then
    oS (fun l => a ⟨l.1, hST l.2⟩) (fun l => b ⟨l.1, hST l.2⟩) else 0, fun x y => ?_⟩
  rw [hoS]
  dsimp only
  by_cases h1 : ∀ l, l ∉ S → x l = y l
  · rw [if_pos h1, if_pos (fun l hl => h1 l (fun h => hl (hST h)))]
    rw [if_pos (fun (l : ↥T) (hl : l.1 ∉ S) => h1 l.1 hl)]
  · rw [if_neg h1]
    by_cases h2 : ∀ l, l ∉ T → x l = y l
    · rw [if_pos h2, if_neg]
      intro h3
      apply h1
      intro l hl
      by_cases hlT : l ∈ T
      · exact h3 ⟨l, hlT⟩ hl
      · exact h2 l hlT
    · rw [if_neg h2]

lemma supp_sub (X Y : Op n d) (S : Finset (Fin n)) (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X - Y) S := by
  obtain ⟨oX, hoX⟩ := hX
  obtain ⟨oY, hoY⟩ := hY
  refine ⟨oX - oY, fun x y => ?_⟩
  rw [Matrix.sub_apply, hoX, hoY]
  split_ifs <;> simp

lemma supp_add (X Y : Op n d) (S : Finset (Fin n)) (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X + Y) S := by
  obtain ⟨oX, hoX⟩ := hX
  obtain ⟨oY, hoY⟩ := hY
  refine ⟨oX + oY, fun x y => ?_⟩
  rw [Matrix.add_apply, hoX, hoY]
  split_ifs <;> simp

lemma supp_zero (S : Finset (Fin n)) : IsSupportedOn (0 : Op n d) S :=
  ⟨0, fun x y => by split_ifs <;> simp⟩

lemma supp_sum {ι : Type*} (s : Finset ι) (f : ι → Op n d) (S : Finset (Fin n))
    (hf : ∀ a ∈ s, IsSupportedOn (f a) S) : IsSupportedOn (∑ a ∈ s, f a) S := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact supp_zero S
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact supp_add _ _ _ (hf a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- `E_j` removes site `j` from the support. -/
lemma Emap_supp (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (j : Fin n) (Φ : Op n d)
    (S : Finset (Fin n)) (hΦ : IsSupportedOn Φ S) : IsSupportedOn (Emap e j Φ) (S.erase j) := by
  obtain ⟨oS, hoS⟩ := hΦ
  by_cases hjS : j ∈ S
  · let ext : (↥(S.erase j) → Fin d) → Fin d → (↥S → Fin d) := fun a s l =>
      if h : l.1 = j then s else a ⟨l.1, Finset.mem_erase.mpr ⟨h, l.2⟩⟩
    refine ⟨fun a b => ∑ s : Fin d, ∑ t : Fin d, star (e j s) * oS (ext a s) (ext b t) * e j t,
      fun x y => ?_⟩
    simp only [Emap]
    have hupd : ∀ (z : Cfg n d) (s : Fin d), (fun l : ↥S => Function.update z j s l) =
        ext (fun l : ↥(S.erase j) => z l) s := by
      intro z s
      funext l
      simp only [ext]
      by_cases h : l.1 = j
      · rw [dif_pos h]; rw [h]; simp
      · rw [dif_neg h, Function.update_of_ne h]
    have hcond : ∀ s t : Fin d, (∀ l, l ∉ S → Function.update x j s l = Function.update y j t l) ↔
        (∀ l, l ∉ S → x l = y l) := by
      intro s t
      constructor
      · intro h l hl
        have hlj : l ≠ j := fun h' => hl (h' ▸ hjS)
        have := h l hl
        rwa [Function.update_of_ne hlj, Function.update_of_ne hlj] at this
      · intro h l hl
        have hlj : l ≠ j := fun h' => hl (h' ▸ hjS)
        rw [Function.update_of_ne hlj, Function.update_of_ne hlj]
        exact h l hl
    simp only [hoS, hcond, hupd]
    have hiff : (∀ l, l ∉ S.erase j → x l = y l) ↔ (x j = y j ∧ ∀ l, l ∉ S → x l = y l) := by
      constructor
      · intro h
        refine ⟨h j (by simp), fun l hl => h l (fun h' => hl (Finset.mem_of_mem_erase h'))⟩
      · rintro ⟨h1, h2⟩ l hl
        by_cases hlj : l = j
        · rw [hlj]; exact h1
        · exact h2 l (fun h' => hl (Finset.mem_erase.mpr ⟨hlj, h'⟩))
    by_cases hc : ∀ l, l ∉ S.erase j → x l = y l
    · obtain ⟨h1, h2⟩ := hiff.mp hc
      rw [if_pos hc, if_pos h1]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
      rw [if_pos h2]
    · rw [if_neg hc]
      by_cases h1 : x j = y j
      · have h2 : ¬ (∀ l, l ∉ S → x l = y l) := fun h2 => hc (hiff.mpr ⟨h1, h2⟩)
        rw [if_pos h1]
        simp [h2]
      · rw [if_neg h1]
  · -- `j ∉ S`: the support is unchanged
    rw [Finset.erase_eq_of_notMem hjS]
    refine ⟨oS, fun x y => ?_⟩
    simp only [Emap]
    have hres : ∀ (z : Cfg n d) (s : Fin d), (fun l : ↥S => Function.update z j s l) =
        (fun l : ↥S => z l) := by
      intro z s
      funext l
      have : l.1 ≠ j := fun h => hjS (h ▸ l.2)
      rw [Function.update_of_ne this]
    have hcond : ∀ s t : Fin d, (∀ l, l ∉ S → Function.update x j s l = Function.update y j t l) ↔
        (s = t ∧ ∀ l, l ∉ S → l ≠ j → x l = y l) := by
      intro s t
      constructor
      · intro h
        refine ⟨by have := h j hjS; simpa using this, fun l hl hlj => ?_⟩
        have := h l hl
        rwa [Function.update_of_ne hlj, Function.update_of_ne hlj] at this
      · rintro ⟨rfl, h⟩ l hl
        by_cases hlj : l = j
        · rw [hlj]; simp
        · rw [Function.update_of_ne hlj, Function.update_of_ne hlj]; exact h l hl hlj
    simp only [hoS, hcond, hres]
    have hiff : (∀ l, l ∉ S → x l = y l) ↔ (x j = y j ∧ ∀ l, l ∉ S → l ≠ j → x l = y l) := by
      constructor
      · intro h; exact ⟨h j hjS, fun l hl _ => h l hl⟩
      · rintro ⟨h1, h2⟩ l hl
        by_cases hlj : l = j
        · rw [hlj]; exact h1
        · exact h2 l hl hlj
    by_cases h1 : x j = y j
    · rw [if_pos h1]
      by_cases h2 : ∀ l, l ∉ S → l ≠ j → x l = y l
      · rw [if_pos (hiff.mpr ⟨h1, h2⟩)]
        have : ∀ s t : Fin d, star (e j s) * (if s = t ∧ (∀ l, l ∉ S → l ≠ j → x l = y l) then
            oS (fun l : ↥S => x l) (fun l : ↥S => y l) else 0) * e j t =
            if s = t then star (e j s) * e j s * oS (fun l : ↥S => x l) (fun l : ↥S => y l) else 0 := by
          intro s t
          by_cases hst : s = t
          · subst hst; rw [if_pos ⟨rfl, h2⟩, if_pos rfl]; ring
          · rw [if_neg (fun h => hst h.1), if_neg hst]; ring
        simp_rw [this]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
        rw [← Finset.sum_mul, unit_inner _ (he j), one_mul]
      · rw [if_neg (fun h => h2 (hiff.mp h).2)]
        apply Finset.sum_eq_zero; intro s _
        apply Finset.sum_eq_zero; intro t _
        rw [if_neg (fun h => h2 h.2)]; ring
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1)]

lemma foldE_supp (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (l : List (Fin n))
    (Φ : Op n d) (S : Finset (Fin n)) (hΦ : IsSupportedOn Φ S) :
    IsSupportedOn (l.foldr (fun j Ψ => Emap e j Ψ) Φ) (S \ l.toFinset) := by
  induction l with
  | nil => simpa using hΦ
  | cons a l ih =>
    simp only [List.foldr_cons, List.toFinset_cons]
    have := Emap_supp e he a _ _ ih
    have heq : (S \ l.toFinset).erase a = S \ insert a l.toFinset := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    rwa [heq] at this

lemma supp_single (X : Op n d) (i : Fin n) (hX : IsSupportedOn X {i}) :
    ∃ m : Matrix (Fin d) (Fin d) ℂ, X = siteOp i m := by
  obtain ⟨o, ho⟩ := hX
  refine ⟨fun s t => o (fun _ => s) (fun _ => t), ?_⟩
  ext x y
  rw [ho]
  simp only [siteOp, Finset.mem_singleton]
  have h1 : (fun l : ↥({i} : Finset (Fin n)) => x l) = fun _ => x i := by
    funext l; have := Finset.mem_singleton.mp l.2; rw [this]
  have h2 : (fun l : ↥({i} : Finset (Fin n)) => y l) = fun _ => y i := by
    funext l; have := Finset.mem_singleton.mp l.2; rw [this]
  rw [h1, h2]

end Support


/-! ### Proposition 4 machinery -/

section P4

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)
local notation "TTd" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)

lemma siteOp_supp (i : Fin n) (u : Matrix (Fin d) (Fin d) ℂ) : IsSupportedOn (siteOp i u : Op n d) {i} := by
  refine ⟨fun a b => u (a ⟨i, Finset.mem_singleton_self i⟩) (b ⟨i, Finset.mem_singleton_self i⟩),
    fun x y => ?_⟩
  simp only [siteOp, Finset.mem_singleton]

lemma comm_of_supp (X : Op n d) (S : Finset (Fin n)) (hX : IsSupportedOn X S) (i : Fin n) (hi : i ∉ S)
    (u : Matrix (Fin d) (Fin d) ℂ) : X * siteOp i u = siteOp i u * X :=
  supp_commute X _ S {i} hX (siteOp_supp i u) (Finset.disjoint_singleton_right.mpr hi)

/-- Norm of a single-site operator. -/
lemma siteOp_norm_le (i : Fin n) (N : Matrix (Fin d) (Fin d) ℂ) :
    ‖(siteOp i N : Op n d)‖ ≤ opNorm N := by
  apply bil_le _ _ (by unfold opNorm; exact norm_nonneg _)
  intro x y
  set xs : ({j : Fin n // j ≠ i} → Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun b => WithLp.toLp 2 (fun s => x (glue1 i s b)) with hxs
  set ys : ({j : Fin n // j ≠ i} → Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun b => WithLp.toLp 2 (fun s => y (glue1 i s b)) with hys
  have hid : inner ℂ x (TT (siteOp i N) y) = ∑ b, inner ℂ (xs b) (TTd N (ys b)) := by
    have h1 : inner ℂ x (TT (siteOp i N) y) =
        FullyConnectedAreaLaw.inner (WithLp.ofLp x) (siteOp i N *ᵥ WithLp.ofLp y) := by
      rw [← inner_toLp]; rfl
    rw [h1]
    unfold FullyConnectedAreaLaw.inner
    rw [sum_cfg i, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [show inner ℂ (xs b) (TTd N (ys b)) = FullyConnectedAreaLaw.inner (fun s => x (glue1 i s b))
      (N *ᵥ (fun s => y (glue1 i s b))) by rw [← inner_toLp_gen]; rfl]
    unfold FullyConnectedAreaLaw.inner
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [siteOp_mulVec]
    rfl
  have hnx : ∑ b, ‖xs b‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
    rw [sum_cfg_r i (fun z => ‖x z‖ ^ 2), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
  have hny : ∑ b, ‖ys b‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
    rw [sum_cfg_r i (fun z => ‖y z‖ ^ 2), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => by positivity))]
  rw [hid]
  have hN : 0 ≤ opNorm N := by unfold opNorm; exact norm_nonneg _
  calc ‖∑ b, inner ℂ (xs b) (TTd N (ys b))‖ ≤ ∑ b, ‖inner ℂ (xs b) (TTd N (ys b))‖ := norm_sum_le _ _
    _ ≤ ∑ b, opNorm N * (‖xs b‖ * ‖ys b‖) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        calc ‖inner ℂ (xs b) (TTd N (ys b))‖ ≤ ‖xs b‖ * ‖TTd N (ys b)‖ := norm_inner_le_norm _ _
          _ ≤ ‖xs b‖ * (opNorm N * ‖ys b‖) :=
              mul_le_mul_of_nonneg_left ((TTd N).le_opNorm _) (norm_nonneg _)
          _ = opNorm N * (‖xs b‖ * ‖ys b‖) := by ring
    _ = opNorm N * ∑ b, ‖xs b‖ * ‖ys b‖ := by rw [Finset.mul_sum]
    _ ≤ opNorm N * (Real.sqrt (∑ b, ‖xs b‖ ^ 2) * Real.sqrt (∑ b, ‖ys b‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hN
    _ = opNorm N * ‖x‖ * ‖y‖ := by
        rw [hnx, hny, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]; ring

end P4


section P4b

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

include he in
lemma Aop_opnorm (i : Fin n) (w : EuclideanSpace ℂ (Fin d)) : ‖Aop e i (WithLp.ofLp w)‖ ≤ ‖w‖ := by
  rw [norm_eq]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => Aop_norm_le e he i w v)

lemma Aop_sandwich (i : Fin n) (v w : Fin d → ℂ) (m : Matrix (Fin d) (Fin d) ℂ) :
    (Aop e i v)ᴴ * siteOp i m * Aop e i w = (FullyConnectedAreaLaw.inner v (m *ᵥ w)) • Pproj e i := by
  unfold Aop Pproj
  rw [siteOp_conjTranspose, siteOp_mul, siteOp_mul, ← siteOp_smul]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, ketbra, Matrix.conjTranspose_apply, star_mul', star_star,
    Matrix.smul_apply, smul_eq_mul, Ploc, FullyConnectedAreaLaw.inner, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun f _ => ?_))
  ring

include he in
lemma telescope (l : List (Fin n)) (Φ : Op n d) (u u' : EuclideanSpace ℂ (Cfg n d)) :
    ‖inner ℂ u (TT (Φ - l.foldr (fun j Ψ => Emap e j Ψ) Φ) u')‖ ≤
      (l.map (fun a => 2 * ‖Φ‖ * (‖TT (Qproj e a) u‖ * ‖u'‖ + ‖u‖ * ‖TT (Qproj e a) u'‖))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    set F := l.foldr (fun j Ψ => Emap e j Ψ) Φ with hF
    have hsplit : Φ - Emap e a F = (Φ - F) + Rmap e a F := by unfold Rmap; abel
    rw [hsplit, map_add, ContinuousLinearMap.add_apply, inner_add_right]
    have h1 := one_site e he (Rmap e a F) a (P_R_P e he a F) u u'
    have h2 : ‖Rmap e a F‖ ≤ 2 * ‖Φ‖ :=
      (Rmap_norm e he a F).trans (by have := foldE_norm e he l Φ; linarith)
    have h3 : ‖inner ℂ u (TT (Rmap e a F) u')‖ ≤
        2 * ‖Φ‖ * (‖TT (Qproj e a) u‖ * ‖u'‖ + ‖u‖ * ‖TT (Qproj e a) u'‖) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    calc _ ≤ ‖inner ℂ u (TT (Φ - F) u')‖ + ‖inner ℂ u (TT (Rmap e a F) u')‖ := norm_add_le _ _
      _ ≤ _ := by linarith [ih, h3]

lemma comm_bound (h : Finset (Fin n) → Op n d) (k : ℕ) (hloc : IsKLocalFamily k h) (i : Fin n)
    (A : Op n d) (hA : ∀ Z : Finset (Fin n), i ∉ Z → h Z * A = A * h Z) :
    ‖ham h * A - A * ham h‖ ≤ 2 * ‖A‖ * ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), ‖h Z‖ := by
  unfold ham
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc ‖∑ Z, (h Z * A - A * h Z)‖ ≤ ∑ Z, ‖h Z * A - A * h Z‖ := norm_sum_le _ _
    _ = ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), ‖h Z * A - A * h Z‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun Z _ => ?_)
        split_ifs with hZ
        · rfl
        · rw [hA Z hZ, sub_self, norm_zero]
    _ ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), 2 * ‖A‖ * ‖h Z‖ := by
        refine Finset.sum_le_sum (fun Z _ => ?_)
        calc ‖h Z * A - A * h Z‖ ≤ ‖h Z * A‖ + ‖A * h Z‖ := norm_sub_le _ _
          _ ≤ ‖h Z‖ * ‖A‖ + ‖A‖ * ‖h Z‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = 2 * ‖A‖ * ‖h Z‖ := by ring
    _ = _ := by rw [Finset.mul_sum]

end P4b


section P4c

local notation "TT" => Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ)

variable (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1)

/-- The `E`-part of the single-site RE term. -/
def Gz (h : Finset (Fin n) → Op n d) (i : Fin n) (Z : Finset (Fin n)) : Op n d :=
  ((Z \ {i}).sort (· ≤ ·)).foldr (fun j Ψ => Emap e j Ψ) (h Z)

lemma reSite_eq (h : Finset (Fin n) → Op n d) (i : Fin n) :
    reSite e h i = ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), Rmap e i (Gz e h i Z) := by
  unfold reSite
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun Z _ => ?_)
  split_ifs with hiZ
  · have : Z.powerset.filter (fun W => W = {i}) = {{i}} := by
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro rfl; exact ⟨Finset.singleton_subset_iff.mpr hiZ, rfl⟩
    rw [this, Finset.sum_singleton]
    unfold reTerm Gz
    rw [Finset.sort_singleton]
    rfl
  · apply Finset.sum_eq_zero
    intro W hW
    obtain ⟨hWZ, rfl⟩ := Finset.mem_filter.mp hW
    exact absurd (Finset.mem_powerset.mp hWZ (Finset.mem_singleton_self i)) hiZ

include he in
lemma Gz_supp (h : Finset (Fin n) → Op n d) (k : ℕ) (hloc : IsKLocalFamily k h) (i : Fin n)
    (Z : Finset (Fin n)) : IsSupportedOn (Gz e h i Z) {i} := by
  have h1 := foldE_supp e he ((Z \ {i}).sort (· ≤ ·)) (h Z) Z (hloc Z).2.1
  rw [Finset.sort_toFinset] at h1
  apply supp_mono _ _ _ _ h1
  intro x hx
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at hx
  simp only [Finset.mem_singleton]
  by_contra hxi
  exact hx.2 ⟨hx.1, hxi⟩

include he in
lemma reSite_site (h : Finset (Fin n) → Op n d) (k : ℕ) (hloc : IsKLocalFamily k h) (i : Fin n) :
    ∃ m : Matrix (Fin d) (Fin d) ℂ, reSite e h i = siteOp i m := by
  apply supp_single
  rw [reSite_eq]
  apply supp_sum
  intro Z _
  unfold Rmap
  apply supp_sub _ _ _ (Gz_supp e he h k hloc i Z)
  have := Emap_supp e he i _ _ (Gz_supp e he h k hloc i Z)
  exact supp_mono _ _ _ (by simp) this

end P4c

section P4d

lemma finner_conjTranspose {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : ι → ℂ) :
    FullyConnectedAreaLaw.inner ψ (A *ᵥ φ) = FullyConnectedAreaLaw.inner (Aᴴ *ᵥ ψ) φ := by
  unfold FullyConnectedAreaLaw.inner
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

lemma proj_norm_le_gen {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) (hP : Pᴴ = P)
    (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [Matrix.star_eq_conjTranspose, hP, hPP] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg P]

lemma cs_fin {ι : Type} [Fintype ι] (a b : ι → ℂ) :
    ‖FullyConnectedAreaLaw.inner a b‖ ≤ vnorm a * vnorm b := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ ι) (WithLp.toLp 2 b)
  rw [inner_toLp_gen] at h
  have ha : ‖(WithLp.toLp 2 a : EuclideanSpace ℂ ι)‖ = vnorm a := by
    rw [EuclideanSpace.norm_eq]; unfold vnorm; congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Complex.sq_norm]
  have hb : ‖(WithLp.toLp 2 b : EuclideanSpace ℂ ι)‖ = vnorm b := by
    rw [EuclideanSpace.norm_eq]; unfold vnorm; congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Complex.sq_norm]
  rwa [ha, hb] at h

end P4d

end P3Aux

set_option maxHeartbeats 4000000 in
open P3Aux in
/-- **Proposition 4** (the mean-field vector is an approximate eigenvector of `H́_i`).
arXiv:2411.02140v3, Proposition 4, SI p. 17 (PDF 28).

Same setting as Lemma 3. For every site `i`:
`‖Q_i H́_i P_i‖ ≤ δ₀ := (ḡ/λ₀)(2δ/Δ)^{1/2}(2^{2k+5/2} + 1 + 3/λ₀)`. -/
theorem solution {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (e : Fin n → Fin d → ℂ) (hmf : IsMeanField Ω e)
    (δ : ℝ) (hrob : ∀ j : Fin n, IsRobustAt (ham h) Ω j δ) (i : Fin n) :
    opNorm (Qproj e i * reSite e h i * Pproj e i) ≤
      (gbar g0 g1 / lambda0 Ω e i) * Real.sqrt (2 * δ / Δ) *
        ((2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) + 1 + 3 / lambda0 Ω e i) := by
  have he : ∀ j, vnorm (e j) = 1 := fun j => (hmf j).1
  have hn : 0 < n := by omega
  have hd : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    subst hd0'
    have := he ⟨0, hn⟩
    unfold vnorm at this
    simp at this
  have hkac2 : ∀ i i' : Fin n, i ≠ i' →
      ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ i' ∈ Z), ‖h Z‖ ≤ g1 / n :=
    fun i i' hii => hkac.2 i i' hii
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hg1 : 0 ≤ g1 := by
    have h1 := hkac2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have h0 : 0 ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) =>
        (⟨0, by omega⟩ : Fin n) ∈ Z ∧ (⟨1, by omega⟩ : Fin n) ∈ Z), ‖h Z‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h2 : 0 ≤ g1 / n := le_trans h0 h1
    have := mul_nonneg h2 hnpos.le
    rwa [div_mul_cancel₀ _ hnpos.ne'] at this
  have hg0 : 0 ≤ g0 := le_trans (norm_nonneg _) (hkac.1 i)
  -- `Σ_{Z ∋ i} ‖h_Z‖ ≤ ḡ` and `Σ_{Z ∋ i} k ‖h_Z‖ [|Z| ≥ 2] ≤ k g₁`
  have hpair : ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i), ‖h Z‖ ≤ g1 := by
    calc _ ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i),
          ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (if j ∈ Z then ‖h Z‖ else 0) := by
          refine Finset.sum_le_sum (fun Z hZ => ?_)
          obtain ⟨-, hiZ, j0, hj0Z, hj0i⟩ := Finset.mem_filter.mp hZ
          have := Finset.single_le_sum (f := fun j => if j ∈ Z then ‖h Z‖ else 0)
            (fun j _ => by split_ifs <;> positivity)
            (Finset.mem_erase.mpr ⟨hj0i, Finset.mem_univ j0⟩)
          rw [if_pos hj0Z] at this
          exact this
      _ = ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i,
          ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i),
            (if j ∈ Z then ‖h Z‖ else 0) := Finset.sum_comm
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, g1 / n := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          refine le_trans ?_ (hkac2 i j (Ne.symm hji))
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_le_sum (fun Z _ => ?_)
          by_cases h1 : i ∈ Z ∧ ∃ j ∈ Z, j ≠ i
          · rw [if_pos h1]
            by_cases h2 : j ∈ Z
            · rw [if_pos h2, if_pos ⟨h1.1, h2⟩]
            · rw [if_neg h2]; split_ifs <;> positivity
          · rw [if_neg h1]; split_ifs <;> positivity
      _ = (n - 1 : ℝ) * (g1 / n) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
          ring
      _ ≤ g1 := by
          have : (n - 1 : ℝ) * (g1 / n) = g1 - g1 / n := by field_simp
          rw [this]
          have : 0 ≤ g1 / n := div_nonneg hg1 hnpos.le
          linarith
  have hsite : ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), ‖h Z‖ ≤ gbar g0 g1 := by
    have hsplit : (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z) ⊆
        insert {i} (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i) := by
      intro Z hZ
      have hiZ := (Finset.mem_filter.mp hZ).2
      by_cases hc : ∃ j ∈ Z, j ≠ i
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiZ, hc⟩)
      · push Not at hc
        have : Z = {i} := by
          ext x; simp only [Finset.mem_singleton]
          exact ⟨fun hx => hc x hx, fun hx => hx ▸ hiZ⟩
        rw [this]; exact Finset.mem_insert_self _ _
    calc _ ≤ ∑ Z ∈ insert {i} (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i),
          ‖h Z‖ := Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => norm_nonneg _)
      _ = ‖h {i}‖ + ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i),
          ‖h Z‖ := by
          rw [Finset.sum_insert]
          intro hmem
          obtain ⟨-, -, j, hj, hji⟩ := Finset.mem_filter.mp hmem
          exact hji (Finset.mem_singleton.mp hj)
      _ ≤ g0 + g1 := add_le_add (hkac.1 i) hpair
      _ = gbar g0 g1 := rfl
  -- `δ ≥ 0`
  have hδ : 0 ≤ δ := by
    have h1 := hrob i 1 (one_mem _) (by simp)
    unfold energyShift at h1
    have : siteOp i (1 : Matrix (Fin d) (Fin d) ℂ) = (1 : Op n d) := siteOp_one i
    rw [this, star_one, one_mul, mul_one, sub_self, norm_zero] at h1
    exact h1
  set Ωe : EuclideanSpace ℂ (Cfg n d) := WithLp.toLp 2 Ω with hΩe
  have hΩn : ‖Ωe‖ = 1 := by rw [hΩe, norm_toLp]; exact hgs.1
  set sq := Real.sqrt (2 * δ / Δ) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hQ : ∀ j, ‖Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (Qproj e j) Ωe‖ ≤ sq := by
    intro j
    have h1 := Q_Omega_sq e he j Ω
    have h2 := (FullyConnectedAreaLaw.proposition_1 g0 g1 h hdn hloc hkac Ω E0 Δ hΔ hgs j δ (hrob j)
      (e j) (hmf j)).2
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; exact h2)
  set lam := lambda0 Ω e i with hlam
  have hPsq := P_Omega_sq e he i Ω
  have hlam0 : 0 ≤ lam := Real.sqrt_nonneg _
  have hPn : ‖Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (Pproj e i) Ωe‖ = lam := by
    rw [hlam, lambda0, ← hPsq, Real.sqrt_sq (norm_nonneg _)]
  -- `λ₀ > 0`
  have hlpos : 0 < lam := by
    have hdom := (hmf i).2
    have htr : ((siteState Ω i).trace).re = 1 := by
      have h1 : (siteState Ω i).trace = ∑ x, Ω x * star (Ω x) := by
        rw [sum_cfg i (fun x => Ω x * star (Ω x))]
        simp only [Matrix.trace, Matrix.diag, siteState, Matrix.of_apply]
      rw [h1, Complex.re_sum]
      have h2 := hgs.1
      unfold vnorm at h2
      have h3 : ∑ x, Complex.normSq (Ω x) = 1 := by
        have h0 : 0 ≤ ∑ x, Complex.normSq (Ω x) := Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
        exact Real.sqrt_eq_one.mp h2
      rw [← h3]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hbasis : ∀ s : Fin d, ((siteState Ω i) s s).re ≤ (expect (siteState Ω i) (e i)).re := by
      intro s
      have h1 := hdom (Pi.single s 1)
      have hv : vnorm (Pi.single s (1 : ℂ) : Fin d → ℂ) = 1 := by
        unfold vnorm
        rw [Finset.sum_eq_single s]
        · simp
        · intro b _ hb; simp [Pi.single_apply, hb]
        · intro h; exact absurd (Finset.mem_univ s) h
      have hex : expect (siteState Ω i) (Pi.single s 1) = (siteState Ω i) s s := by
        simp only [expect, FullyConnectedAreaLaw.inner, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single s]
        · rw [Finset.sum_eq_single s]
          · simp
          · intro b _ hb; simp [Pi.single_apply, hb]
          · intro h; exact absurd (Finset.mem_univ s) h
        · intro b _ hb; simp [Pi.single_apply, hb]
        · intro h; exact absurd (Finset.mem_univ s) h
      rw [hex, hv] at h1
      simpa using h1
    have hsum : (1 : ℝ) ≤ d * (expect (siteState Ω i) (e i)).re := by
      rw [← htr]
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      calc ∑ s, ((siteState Ω i) s s).re ≤ ∑ _s : Fin d, (expect (siteState Ω i) (e i)).re :=
            Finset.sum_le_sum (fun s _ => hbasis s)
        _ = d * (expect (siteState Ω i) (e i)).re := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : 0 < (expect (siteState Ω i) (e i)).re := by
      by_contra hc; push Not at hc
      have : (d : ℝ) * (expect (siteState Ω i) (e i)).re ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hc
      linarith
    rw [hlam, lambda0]
    exact Real.sqrt_pos.mpr hpos
  obtain ⟨m, hm⟩ := reSite_site e he h k hloc i
  set TTc := Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) with hTTc
  set u : (Fin d → ℂ) → EuclideanSpace ℂ (Cfg n d) := fun w => (1 / (lam : ℂ)) • TTc (Aop e i w) Ωe
    with hu
  have hlne : (lam : ℂ) ≠ 0 := by exact_mod_cast hlpos.ne'
  have hPΩ : inner ℂ Ωe (TTc (Pproj e i) Ωe) = ((lam : ℂ)) ^ 2 := by
    have h1 := inner_mul (Pproj e i) (Pproj e i) Ωe Ωe
    rw [P_mul e he, P_herm] at h1
    rw [h1, inner_self_eq_norm_sq_to_K, hPn]
    simp
  have hu_inner : ∀ (v w : Fin d → ℂ) (M : Matrix (Fin d) (Fin d) ℂ),
      inner ℂ (u v) (TTc (siteOp i M) (u w)) = FullyConnectedAreaLaw.inner v (M *ᵥ w) := by
    intro v w M
    simp only [hu]
    rw [map_smul, inner_smul_left, inner_smul_right, ← ContinuousLinearMap.mul_apply, ← map_mul]
    have h1 := inner_mul (Aop e i v)ᴴ (siteOp i M * Aop e i w) Ωe Ωe
    rw [Matrix.conjTranspose_conjTranspose] at h1
    rw [← h1, show (Aop e i v)ᴴ * (siteOp i M * Aop e i w) = (Aop e i v)ᴴ * siteOp i M * Aop e i w from
      (mul_assoc _ _ _).symm, Aop_sandwich, map_smul, ContinuousLinearMap.smul_apply, inner_smul_right,
      hPΩ]
    have : (starRingEnd ℂ) (1 / (lam : ℂ)) = 1 / (lam : ℂ) := by
      rw [map_div₀, map_one, Complex.conj_ofReal]
    rw [this]
    field_simp
  have hu_zero : ∀ (v : Fin d → ℂ) (X : Op n d), (∀ M, X * siteOp i M = siteOp i M * X) →
      FullyConnectedAreaLaw.inner v (e i) = 0 → inner ℂ (u v) (TTc X (u (e i))) = 0 := by
    intro v X hX hv
    simp only [hu]
    rw [map_smul, inner_smul_left, inner_smul_right, ← ContinuousLinearMap.mul_apply, ← map_mul]
    have h1 := inner_mul (Aop e i v)ᴴ (X * Aop e i (e i)) Ωe Ωe
    rw [Matrix.conjTranspose_conjTranspose] at h1
    rw [← h1]
    have hc : (Aop e i v)ᴴ * X = X * (Aop e i v)ᴴ := by
      unfold Aop; rw [siteOp_conjTranspose]; exact (hX _).symm
    have h2 : (Aop e i v)ᴴ * (X * Aop e i (e i)) = X * ((Aop e i v)ᴴ * siteOp i 1 * Aop e i (e i)) := by
      rw [siteOp_one, mul_one, ← mul_assoc, hc, mul_assoc]
    rw [h2, Aop_sandwich, Matrix.one_mulVec, hv, zero_smul, mul_zero, map_zero,
      ContinuousLinearMap.zero_apply, inner_zero_right, mul_zero, mul_zero]
  have hun : ∀ w : EuclideanSpace ℂ (Fin d), ‖u (WithLp.ofLp w)‖ = ‖w‖ := by
    intro w
    have h1 := Aop_sq e he i w Ωe
    rw [hPn] at h1
    have h2 : ‖TTc (Aop e i (WithLp.ofLp w)) Ωe‖ = ‖w‖ * lam := by
      rw [← Real.sqrt_sq (norm_nonneg _), h1, ← mul_pow, Real.sqrt_sq (by positivity)]
    simp only [hu]
    rw [norm_smul, h2, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlam0]
    field_simp
  have huQ : ∀ (w : EuclideanSpace ℂ (Fin d)) (j : Fin n), j ≠ i →
      ‖TTc (Qproj e j) (u (WithLp.ofLp w))‖ ≤ (1 / lam) * ‖w‖ * sq := by
    intro w j hji
    simp only [hu]
    rw [map_smul, norm_smul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlam0,
      ← ContinuousLinearMap.mul_apply, ← map_mul]
    have hcomm : Qproj e j * Aop e i (WithLp.ofLp w) = Aop e i (WithLp.ofLp w) * Qproj e j :=
      siteOp_comm j i hji _ _
    rw [hcomm, map_mul, ContinuousLinearMap.mul_apply]
    have := (Aop_norm_le e he i w _).trans (mul_le_mul_of_nonneg_left (hQ j) (norm_nonneg w))
    calc 1 / lam * ‖TTc (Aop e i (WithLp.ofLp w)) (TTc (Qproj e j) Ωe)‖
        ≤ 1 / lam * (‖w‖ * sq) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / lam * ‖w‖ * sq := by ring
  set e' : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (e i) with he'
  have he'n : ‖e'‖ = 1 := by
    rw [he', EuclideanSpace.norm_eq]
    have := he i
    unfold vnorm at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Complex.sq_norm]
  have hue_n : ‖u (e i)‖ = 1 := by
    have := hun e'
    rw [he'n] at this
    exact this
  have hueQ : ∀ j, j ≠ i → ‖TTc (Qproj e j) (u (e i))‖ ≤ (1 / lam) * sq := by
    intro j hji
    have := huQ e' j hji
    rw [he'n, mul_one] at this
    exact this
  -- the Hamiltonian
  have hHh : (ham h)ᴴ = ham h := by
    unfold ham
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun Z _ => (hloc Z).1)
  set H' : Op n d := ham h - (E0 : ℂ) • (1 : Op n d) with hH'
  have hH'h : H'ᴴ = H' := by
    rw [hH', Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hHh]
    congr 1
    simp
  have hH'Ω : TTc H' Ωe = 0 := by
    rw [TT_toLp]
    have : H' *ᵥ Ω = 0 := by
      rw [hH', Matrix.sub_mulVec, hgs.2.1, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
    rw [this]; rfl
  have hsite_bound : ∀ v : EuclideanSpace ℂ (Fin d), FullyConnectedAreaLaw.inner (WithLp.ofLp v) (e i) = 0 →
      ‖FullyConnectedAreaLaw.inner (WithLp.ofLp v) (m *ᵥ e i)‖ ≤
        (2 * gbar g0 g1 * sq / lam ^ 2 + 4 * k * g1 * sq / lam) * ‖v‖ := by
    intro v hv
    set uv := u (WithLp.ofLp v) with huv
    set ue := u (e i) with hue
    have hPue : TTc (Pproj e i) Ωe = (lam : ℂ) • ue := by
      rw [hue]; simp only [hu]; rw [smul_smul, mul_one_div_cancel hlne, one_smul]; rfl
    have hsplit : Ωe = (lam : ℂ) • ue + TTc (Qproj e i) Ωe := by
      rw [← hPue, ← ContinuousLinearMap.add_apply, ← map_add, PQ_add, map_one]; rfl
    have hvu : inner ℂ uv ue = 0 := by
      have := hu_inner (WithLp.ofLp v) (e i) 1
      rw [siteOp_one, map_one, ContinuousLinearMap.one_apply, Matrix.one_mulVec, hv] at this
      exact this
    have hdecomp : inner ℂ uv (TTc (ham h) ue) = FullyConnectedAreaLaw.inner (WithLp.ofLp v) (m *ᵥ e i) +
        ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z),
          inner ℂ uv (TTc (h Z - Gz e h i Z) ue) := by
      have hsum : inner ℂ uv (TTc (ham h) ue) = ∑ Z, inner ℂ uv (TTc (h Z) ue) := by
        unfold ham; rw [map_sum, ContinuousLinearMap.sum_apply, inner_sum]
      have hreS : FullyConnectedAreaLaw.inner (WithLp.ofLp v) (m *ᵥ e i) =
          ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z),
            inner ℂ uv (TTc (Rmap e i (Gz e h i Z)) ue) := by
        rw [← hu_inner, ← hm, reSite_eq, map_sum, ContinuousLinearMap.sum_apply, inner_sum]
      rw [hsum, hreS, ← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun Z _ => ?_)
      split_ifs with hiZ
      · have hEz : inner ℂ uv (TTc (Emap e i (Gz e h i Z)) ue) = 0 := by
          apply hu_zero _ _ _ hv
          intro M
          have hs := Emap_supp e he i _ _ (Gz_supp e he h k hloc i Z)
          rw [Finset.erase_singleton] at hs
          exact comm_of_supp _ ∅ hs i (Finset.notMem_empty i) M
        have hsplitZ : h Z = (Rmap e i (Gz e h i Z)) + (h Z - Gz e h i Z) + Emap e i (Gz e h i Z) := by
          unfold Rmap; abel
        conv_lhs => rw [hsplitZ]
        rw [map_add, map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
          inner_add_right, inner_add_right, hEz, add_zero]
      · exact hu_zero _ _ (fun M => comm_of_supp (h Z) Z (hloc Z).2.1 i hiZ M) hv
    -- the eigen-equation
    have h0 : inner ℂ uv (TTc H' Ωe) = 0 := by rw [hH'Ω, inner_zero_right]
    have hT1 : TTc ((E0 : ℂ) • (1 : Op n d)) ue = (E0 : ℂ) • ue := by
      have hT0 : TTc ((E0 : ℂ) • (1 : Op n d)) = (E0 : ℂ) • TTc 1 := map_smul TTc (E0 : ℂ) (1 : Op n d)
      rw [hT0, map_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    have hH'ue : inner ℂ uv (TTc H' ue) = inner ℂ uv (TTc (ham h) ue) := by
      rw [hH', map_sub, ContinuousLinearMap.sub_apply, hT1, inner_sub_right, inner_smul_right, hvu,
        mul_zero, sub_zero]
    set B := inner ℂ uv (TTc H' (TTc (Qproj e i) Ωe)) with hB
    set T := ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z),
      inner ℂ uv (TTc (h Z - Gz e h i Z) ue) with hT
    set KEY := FullyConnectedAreaLaw.inner (WithLp.ofLp v) (m *ᵥ e i) with hKEY
    have heq : (lam : ℂ) * (KEY + T) + B = 0 := by
      rw [hsplit, map_add, map_smul, inner_add_right, inner_smul_right, hH'ue, hdecomp] at h0
      exact h0
    have hKEY_eq : KEY = -(B / (lam : ℂ)) - T := by
      field_simp
      linear_combination heq
    -- bound on `B`
    have hBb : ‖B‖ ≤ (1 / lam) * (2 * ‖v‖ * gbar g0 g1) * sq := by
      have h1 : B = inner ℂ (TTc H' uv) (TTc (Qproj e i) Ωe) := by
        rw [hB]
        have := inner_mul H' 1 uv (TTc (Qproj e i) Ωe)
        rw [mul_one, hH'h, map_one, ContinuousLinearMap.one_apply] at this
        exact this
      have h2 : TTc H' uv = (1 / (lam : ℂ)) • TTc (ham h * Aop e i (WithLp.ofLp v) -
          Aop e i (WithLp.ofLp v) * ham h) Ωe := by
        set A := Aop e i (WithLp.ofLp v) with hA
        have h3 : TTc (A * H') Ωe = 0 := by
          rw [map_mul, ContinuousLinearMap.mul_apply, hH'Ω, map_zero]
        have h4 : ham h * A - A * ham h = H' * A - A * H' := by
          rw [hH', sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
        have h5 : TTc (H' * A) Ωe = TTc (ham h * A - A * ham h) Ωe := by
          rw [h4, map_sub, ContinuousLinearMap.sub_apply, h3, sub_zero]
        calc TTc H' uv = TTc H' ((1 / (lam : ℂ)) • TTc A Ωe) := rfl
          _ = (1 / (lam : ℂ)) • TTc H' (TTc A Ωe) := map_smul _ _ _
          _ = (1 / (lam : ℂ)) • TTc (H' * A) Ωe := by rw [map_mul, ContinuousLinearMap.mul_apply]
          _ = _ := by rw [h5]
      have hcb := comm_bound h k hloc i (Aop e i (WithLp.ofLp v))
        (fun Z hZ => comm_of_supp (h Z) Z (hloc Z).2.1 i hZ _)
      have hAn := Aop_opnorm e he i v
      have h5 : ‖TTc H' uv‖ ≤ (1 / lam) * (2 * ‖v‖ * gbar g0 g1) := by
        rw [h2, norm_smul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hlam0]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ‖TTc (ham h * Aop e i (WithLp.ofLp v) - Aop e i (WithLp.ofLp v) * ham h) Ωe‖
            ≤ ‖ham h * Aop e i (WithLp.ofLp v) - Aop e i (WithLp.ofLp v) * ham h‖ * ‖Ωe‖ := apply_le _ _
          _ ≤ (2 * ‖Aop e i (WithLp.ofLp v)‖ *
                ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), ‖h Z‖) * 1 := by
              rw [hΩn]; exact mul_le_mul_of_nonneg_right hcb zero_le_one
          _ ≤ 2 * ‖v‖ * gbar g0 g1 := by
              rw [mul_one]
              have hs0 : 0 ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), ‖h Z‖ :=
                Finset.sum_nonneg (fun _ _ => norm_nonneg _)
              have := mul_le_mul hAn hsite hs0 (norm_nonneg _)
              nlinarith
      rw [h1]
      calc ‖inner ℂ (TTc H' uv) (TTc (Qproj e i) Ωe)‖ ≤ ‖TTc H' uv‖ * ‖TTc (Qproj e i) Ωe‖ :=
            norm_inner_le_norm _ _
        _ ≤ (1 / lam) * (2 * ‖v‖ * gbar g0 g1) * sq := by
            have hgb : 0 ≤ gbar g0 g1 := by unfold gbar; linarith
            exact mul_le_mul h5 (hQ i) (norm_nonneg _) (by positivity)
    -- bound on `T`
    have hTb : ‖T‖ ≤ k * (4 * (1 / lam) * ‖v‖ * sq) * g1 := by
      set c := 4 * (1 / lam) * ‖v‖ * sq with hc
      have hc0 : 0 ≤ c := by positivity
      have hterm : ∀ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z),
          ‖inner ℂ uv (TTc (h Z - Gz e h i Z) ue)‖ ≤
            if (∃ j ∈ Z, j ≠ i) then k * c * ‖h Z‖ else 0 := by
        intro Z hZ
        have hiZ := (Finset.mem_filter.mp hZ).2
        have htel := telescope e he ((Z \ {i}).sort (· ≤ ·)) (h Z) uv ue
        have hle : (((Z \ {i}).sort (· ≤ ·)).map (fun a => 2 * ‖h Z‖ *
            (‖TTc (Qproj e a) uv‖ * ‖ue‖ + ‖uv‖ * ‖TTc (Qproj e a) ue‖))).sum ≤
            ((Z \ {i}).sort (· ≤ ·)).length • (c / 2 * ‖h Z‖ * 2) := by
          rw [← List.length_map (f := fun a => 2 * ‖h Z‖ *
            (‖TTc (Qproj e a) uv‖ * ‖ue‖ + ‖uv‖ * ‖TTc (Qproj e a) ue‖))]
          apply List.sum_le_card_nsmul
          intro x hx
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          have haZ := (Finset.mem_sort _).mp ha
          have hai : a ≠ i := by
            have := (Finset.mem_sdiff.mp haZ).2; simpa using this
          have h1 := huQ v a hai
          have h2 := hueQ a hai
          rw [hue_n, hun v]
          have hhZ := norm_nonneg (h Z)
          calc 2 * ‖h Z‖ * (‖TTc (Qproj e a) uv‖ * 1 + ‖v‖ * ‖TTc (Qproj e a) ue‖)
              ≤ 2 * ‖h Z‖ * ((1 / lam) * ‖v‖ * sq * 1 + ‖v‖ * ((1 / lam) * sq)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply add_le_add
                · exact mul_le_mul_of_nonneg_right h1 zero_le_one
                · exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
            _ = c / 2 * ‖h Z‖ * 2 := by rw [hc]; ring
        have hlen : ((Z \ {i}).sort (· ≤ ·)).length = (Z \ {i}).card := Finset.length_sort _
        by_cases hc' : ∃ j ∈ Z, j ≠ i
        · rw [if_pos hc']
          by_cases hk : k < Z.card
          · have h0 : h Z = 0 := (hloc Z).2.2 hk
            have : h Z - Gz e h i Z = 0 := by
              unfold Gz; rw [h0]
              have : ∀ l : List (Fin n), l.foldr (fun j Ψ => Emap e j Ψ) (0 : Op n d) = 0 := by
                intro l; induction l with
                | nil => rfl
                | cons a l ih => simp only [List.foldr_cons, ih, Emap_zero]
              rw [this, sub_zero]
            rw [this, map_zero, ContinuousLinearMap.zero_apply, inner_zero_right, norm_zero, h0, norm_zero,
              mul_zero]
          · push Not at hk
            have hcard : ((Z \ {i}).card : ℝ) ≤ k := by
              have := Finset.card_le_card (Finset.sdiff_subset (s := Z) (t := {i}))
              exact_mod_cast le_trans this hk
            refine htel.trans (hle.trans ?_)
            rw [hlen, nsmul_eq_mul]
            have : c / 2 * ‖h Z‖ * 2 = c * ‖h Z‖ := by ring
            rw [this]
            have := mul_nonneg hc0 (norm_nonneg (h Z))
            nlinarith
        · rw [if_neg hc']
          push Not at hc'
          have hZi : Z \ {i} = ∅ := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
              not_and, not_not]
            exact fun hx => hc' x hx
          have hzero : ((Z \ {i}).sort (· ≤ ·)).length = 0 := by
            rw [hlen, hZi, Finset.card_empty]
          rw [hzero, zero_nsmul] at hle
          exact htel.trans hle
      calc ‖T‖ ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z),
            ‖inner ℂ uv (TTc (h Z - Gz e h i Z) ue)‖ := norm_sum_le _ _
        _ ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z),
            (if (∃ j ∈ Z, j ≠ i) then k * c * ‖h Z‖ else 0) := Finset.sum_le_sum hterm
        _ = k * c * ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ ∃ j ∈ Z, j ≠ i),
            ‖h Z‖ := by
            rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun Z _ => ?_)
            by_cases h1 : i ∈ Z
            · by_cases h2 : ∃ j ∈ Z, j ≠ i
              · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
              · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
            · rw [if_neg h1, if_neg (fun h => h1 h.1)]
        _ ≤ k * c * g1 := mul_le_mul_of_nonneg_left hpair (by positivity)
    rw [hKEY_eq]
    calc ‖-(B / (lam : ℂ)) - T‖ ≤ ‖B / (lam : ℂ)‖ + ‖T‖ := by
          rw [sub_eq_add_neg, ← neg_add, norm_neg]; exact norm_add_le _ _
      _ ≤ (1 / lam) * ((1 / lam) * (2 * ‖v‖ * gbar g0 g1) * sq) + k * (4 * (1 / lam) * ‖v‖ * sq) * g1 := by
          apply add_le_add _ hTb
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlam0, div_eq_mul_inv, mul_comm,
            ← one_div]
          exact mul_le_mul_of_nonneg_left hBb (by positivity)
      _ = (2 * gbar g0 g1 * sq / lam ^ 2 + 4 * k * g1 * sq / lam) * ‖v‖ := by
          field_simp
  -- the operator `Q_i H́_i P_i` is a single-site operator
  set N : Matrix (Fin d) (Fin d) ℂ := Qloc (e i) * m * Ploc (e i) with hN
  have hop : Qproj e i * reSite e h i * Pproj e i = siteOp i N := by
    rw [hm]; unfold Qproj Pproj; rw [siteOp_mul, siteOp_mul]
  have hgb : 0 ≤ gbar g0 g1 := by unfold gbar; linarith
  set C0 := 2 * gbar g0 g1 * sq / lam ^ 2 + 4 * k * g1 * sq / lam with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hNb : opNorm N ≤ C0 := by
    apply bil_le_gen _ _ hC00
    intro α β
    set a := WithLp.ofLp α with ha
    set b := WithLp.ofLp β with hb
    have h1 : inner ℂ α (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) N β) =
        FullyConnectedAreaLaw.inner a (N *ᵥ b) := by rw [← inner_toLp_gen]; rfl
    have hPb : Ploc (e i) *ᵥ b = (FullyConnectedAreaLaw.inner (e i) b) • e i := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Ploc, ketbra, Pi.smul_apply, smul_eq_mul,
        FullyConnectedAreaLaw.inner, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      ring
    have hQe : Qloc (e i) *ᵥ e i = 0 := by
      have : Ploc (e i) *ᵥ e i = e i := by
        ext x
        simp only [Matrix.mulVec, dotProduct, Ploc, ketbra]
        have : ∀ y, e i x * star (e i y) * e i y = e i x * (star (e i y) * e i y) := fun y => by ring
        simp_rw [this]
        rw [← Finset.mul_sum, unit_inner _ (he i), mul_one]
      rw [Qloc, Matrix.sub_mulVec, Matrix.one_mulVec, this, sub_self]
    set va := Qloc (e i) *ᵥ a with hva
    have hva_perp : FullyConnectedAreaLaw.inner va (e i) = 0 := by
      have hsw : FullyConnectedAreaLaw.inner a (Qloc (e i) *ᵥ e i) =
          FullyConnectedAreaLaw.inner (Qloc (e i) *ᵥ a) (e i) := by
        rw [finner_conjTranspose, Qloc_herm]
      rw [hva, ← hsw, hQe]
      simp [FullyConnectedAreaLaw.inner]
    have h2 : FullyConnectedAreaLaw.inner a (N *ᵥ b) =
        FullyConnectedAreaLaw.inner (e i) b * FullyConnectedAreaLaw.inner va (m *ᵥ e i) := by
      have hNb' : N *ᵥ b = (FullyConnectedAreaLaw.inner (e i) b) • (Qloc (e i) *ᵥ (m *ᵥ e i)) := by
        rw [hN, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPb, Matrix.mulVec_smul,
          Matrix.mulVec_smul]
      have hs : ∀ (c : ℂ) (w : Fin d → ℂ), FullyConnectedAreaLaw.inner a (c • w) =
          c * FullyConnectedAreaLaw.inner a w := by
        intro c w
        simp only [FullyConnectedAreaLaw.inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring)
      rw [hNb', hs]
      congr 1
      rw [finner_conjTranspose (Qloc (e i)) a (m *ᵥ e i), Qloc_herm]
    have h3 := hsite_bound (WithLp.toLp 2 va) hva_perp
    have h4 : ‖(WithLp.toLp 2 va : EuclideanSpace ℂ (Fin d))‖ ≤ ‖α‖ := by
      have : (WithLp.toLp 2 va : EuclideanSpace ℂ (Fin d)) =
          Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Qloc (e i)) α := rfl
      rw [this]
      calc ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Qloc (e i)) α‖
          ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Qloc (e i))‖ * ‖α‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖α‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact proj_norm_le_gen _ (Qloc_herm _) (Qloc_mul _ (he i))
        _ = ‖α‖ := one_mul _
    have h5 : ‖FullyConnectedAreaLaw.inner (e i) b‖ ≤ ‖β‖ := by
      have := cs_fin (e i) b
      rw [he i, one_mul] at this
      have hb' : vnorm b = ‖β‖ := by
        rw [EuclideanSpace.norm_eq]; unfold vnorm; congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_); rw [Complex.sq_norm]
      rwa [hb'] at this
    rw [h1, h2, norm_mul]
    calc ‖FullyConnectedAreaLaw.inner (e i) b‖ * ‖FullyConnectedAreaLaw.inner va (m *ᵥ e i)‖
        ≤ ‖β‖ * (C0 * ‖α‖) := mul_le_mul h5 (h3.trans (mul_le_mul_of_nonneg_left h4 hC00))
          (norm_nonneg _) (norm_nonneg _)
      _ = C0 * ‖α‖ * ‖β‖ := by ring
  have hfinal : C0 ≤ gbar g0 g1 / lam * sq * ((2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) + 1 + 3 / lam) := by
    have hpow : (4 : ℝ) * k ≤ (2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) := by
      have h1 : (2 : ℝ) ^ ((2 * k + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        push_cast; linarith
      rw [Real.rpow_natCast] at h1
      have h2 : (2 : ℝ) ^ (2 * k + 2) = 4 * 4 ^ k := by
        rw [pow_add, pow_mul]; norm_num; ring
      have h3 : (k : ℝ) ≤ 4 ^ k := by
        have := Nat.lt_pow_self (by norm_num : 1 < 4) (n := k)
        exact_mod_cast this.le
      linarith
    have hg1b : g1 ≤ gbar g0 g1 := by unfold gbar; linarith
    rw [hC0]
    have hA : 0 ≤ sq / lam := by positivity
    have hB : 0 ≤ gbar g0 g1 * sq / lam ^ 2 := by positivity
    have e1 : 4 * k * g1 * sq / lam ≤ gbar g0 g1 / lam * sq * (2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) := by
      have : 4 * k * g1 ≤ (2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) * gbar g0 g1 :=
        mul_le_mul hpow hg1b hg1 (by positivity)
      calc 4 * k * g1 * sq / lam = (4 * k * g1) * (sq / lam) := by ring
        _ ≤ ((2 : ℝ) ^ (2 * (k : ℝ) + 5 / 2) * gbar g0 g1) * (sq / lam) :=
            mul_le_mul_of_nonneg_right this hA
        _ = _ := by ring
    have e2 : 2 * gbar g0 g1 * sq / lam ^ 2 ≤ gbar g0 g1 / lam * sq * (3 / lam) := by
      have : gbar g0 g1 / lam * sq * (3 / lam) = 3 * (gbar g0 g1 * sq / lam ^ 2) := by
        field_simp
      rw [this]
      have : 2 * gbar g0 g1 * sq / lam ^ 2 = 2 * (gbar g0 g1 * sq / lam ^ 2) := by ring
      rw [this]
      linarith
    have e3 : 0 ≤ gbar g0 g1 / lam * sq := by positivity
    nlinarith [e1, e2, e3]
  rw [hop]
  calc opNorm (siteOp i N : Op n d) = ‖(siteOp i N : Op n d)‖ := rfl
    _ ≤ opNorm N := siteOp_norm_le i N
    _ ≤ C0 := hNb
    _ ≤ _ := hfinal
