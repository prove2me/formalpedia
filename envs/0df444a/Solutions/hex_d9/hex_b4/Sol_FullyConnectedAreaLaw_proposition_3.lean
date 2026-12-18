-- Prove2me | solution 1 for FullyConnectedAreaLaw.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:03:05.44131+00:00
-- url     : https://prove2.me/submissions/3602ad51-db4f-4ad6-af74-116395996e0b

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_a0.hex_63.Def_FullyConnectedAreaLaw_RE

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

end P3Aux

open P3Aux in
/-- **Proposition 3** (multi-site terms under `Π_{≤z}`). arXiv:2411.02140v3, Proposition 3,
SI p. 15 (PDF 26).

Standing model as in Lemma 2 (only the `k`-local family and (S.5) are used). For any unit
reference vectors `e_i` (the paper's `|0⟩_i`), the RE decomposition of `(h_Z)` with respect
to them, and every real `z ≥ 0`: `‖Π_{≤z} H́^{(≥2)} Π_{≤z}‖ ≤ 2^{2k+2} g₁ z`. -/
theorem solution {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (e : Fin n → Fin d → ℂ) (he : ∀ i, vnorm (e i) = 1) (z : ℝ) (hz : 0 ≤ z) :
    opNorm (piLe e z * reMulti e h * piLe e z) ≤ 2 ^ (2 * k + 2) * g1 * z := by
  have hn : 0 < n := by omega
  have hd : 0 < d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    subst hd0'
    have := he ⟨0, hn⟩
    unfold vnorm at this
    simp at this
  have hn2 : 2 ≤ n := by omega
  have hkac2 : ∀ i i' : Fin n, i ≠ i' →
      ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z ∧ i' ∈ Z), ‖h Z‖ ≤ g1 / n :=
    fun i i' hii => hkac.2 i i' hii
  have hg1 : 0 ≤ g1 := by
    have h1 := hkac2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    have h0 : 0 ≤ ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) =>
        (⟨0, by omega⟩ : Fin n) ∈ Z ∧ (⟨1, by omega⟩ : Fin n) ∈ Z), ‖h Z‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h2 : 0 ≤ g1 / n := le_trans h0 h1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_nonneg h2 hnpos.le
    rwa [div_mul_cancel₀ _ hnpos.ne'] at this
  have hC : 4 * 3 ^ k * g1 * z ≤ 2 ^ (2 * k + 2) * g1 * z := by
    have h34 : (3 : ℝ) ^ k ≤ 4 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h4 : (2 : ℝ) ^ (2 * k + 2) = 4 * 4 ^ k := by
      rw [pow_add, pow_mul]; norm_num; ring
    rw [h4]
    have := mul_nonneg hg1 hz
    nlinarith [mul_le_mul_of_nonneg_right h34 this]
  show ‖piLe e z * reMulti e h * piLe e z‖ ≤ 2 ^ (2 * k + 2) * g1 * z
  refine le_trans (bil_le _ (4 * 3 ^ k * g1 * z) (by positivity) ?_) hC
  intro ψ φ
  have hPLh := piLe_herm e z
  have hPLi := piLe_idem e he z
  have hPLn : ‖piLe e z‖ ≤ 1 := proj_norm_le _ hPLh hPLi
  rw [mul_assoc, inner_mul, hPLh, map_mul, ContinuousLinearMap.mul_apply]
  set ψ' := Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (piLe e z) ψ with hψdef
  set φ' := Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (piLe e z) φ with hφdef
  have hψ' : Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (piLe e z) ψ' = ψ' := by
    rw [hψdef, ← ContinuousLinearMap.mul_apply, ← map_mul, hPLi]
  have hφ' : Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (piLe e z) φ' = φ' := by
    rw [hφdef, ← ContinuousLinearMap.mul_apply, ← map_mul, hPLi]
  have hψn : ‖ψ'‖ ≤ ‖ψ‖ := (apply_le _ _).trans (by nlinarith [norm_nonneg ψ])
  have hφn : ‖φ'‖ ≤ ‖φ‖ := (apply_le _ _).trans (by nlinarith [norm_nonneg φ])
  have hM := main_est g1 h hloc hkac2 e he ψ' φ'
  have hT := tau_sum e he z hz ψ' φ' hψ' hφ'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc ‖inner ℂ ψ' (Matrix.toEuclideanCLM (n := Cfg n d) (𝕜 := ℂ) (reMulti e h) φ')‖
      ≤ 3 ^ k * (g1 / n) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, tau e ψ' φ' p := hM
    _ ≤ 3 ^ k * (g1 / n) * (4 * n * z * ‖ψ'‖ * ‖φ'‖) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 4 * 3 ^ k * g1 * z * ‖ψ'‖ * ‖φ'‖ := by field_simp
    _ ≤ 4 * 3 ^ k * g1 * z * ‖ψ‖ * ‖φ‖ := by
        have h0 : 0 ≤ 4 * 3 ^ k * g1 * z := by positivity
        have := mul_le_mul hψn hφn (norm_nonneg _) (norm_nonneg _)
        calc 4 * 3 ^ k * g1 * z * ‖ψ'‖ * ‖φ'‖ = 4 * 3 ^ k * g1 * z * (‖ψ'‖ * ‖φ'‖) := by ring
          _ ≤ 4 * 3 ^ k * g1 * z * (‖ψ‖ * ‖φ‖) := mul_le_mul_of_nonneg_left this h0
          _ = _ := by ring
