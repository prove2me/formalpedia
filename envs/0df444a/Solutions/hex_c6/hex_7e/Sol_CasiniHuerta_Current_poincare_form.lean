-- Prove2me | solution 1 for CasiniHuerta.Current.poincare_form
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:14.707952+00:00
-- url     : https://prove2.me/submissions/5e4b2f9e-16e8-42ca-b113-b8a397eabaa2

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent

section  -- helper module CHPoinc
namespace CHPoinc
open CasiniHuerta.Current Matrix

variable {D : ℕ}

theorem mink_comm (v w : Fin D → ℝ) : minkowski v w = minkowski w v := by
  unfold minkowski; congr 1; funext i; ring

theorem mink_single (v : Fin D → ℝ) (i : Fin D) : minkowski v (Pi.single i 1) = metricSign i * v i := by
  unfold minkowski; rw [Fintype.sum_eq_single i]; · simp
  · intro j hj; simp [hj]

theorem lorentz_of_preserves (Λ : Matrix (Fin D) (Fin D) ℝ)
    (h : ∀ v w, minkowski (Λ *ᵥ v) (Λ *ᵥ w) = minkowski v w) : IsLorentz Λ := by
  unfold IsLorentz minkowskiMatrix
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [mink_single] at this
  have hc : ∀ i, Λ *ᵥ Pi.single i 1 = fun k => Λ k i := by
    intro i; funext k; simp [mulVec, dotProduct, Pi.single_apply]
  rw [hc, hc] at this
  have lhs : (Λᵀ * diagonal (metricSign : Fin D → ℝ) * Λ : Matrix (Fin D) (Fin D) ℝ) i j = minkowski (fun k => Λ k i) (fun k => Λ k j) := by
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, minkowski]
    congr 1; funext k; ring
  rw [lhs, this, diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem mink_sub_smul_left (v n w : Fin D → ℝ) (a : ℝ) :
    minkowski (v - a • n) w = minkowski v w - a * minkowski n w := by
  unfold minkowski; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem mink_sub_smul_right (v n w : Fin D → ℝ) (a : ℝ) :
    minkowski w (v - a • n) = minkowski w v - a * minkowski w n := by
  rw [mink_comm, mink_sub_smul_left, mink_comm v, mink_comm n]

noncomputable def refl (n : Fin D → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 2 / minkowski n n * n i * (metricSign j * n j)

theorem refl_mulVec (n v : Fin D → ℝ) :
    refl n *ᵥ v = v - (2 / minkowski n n * minkowski n v) • n := by
  funext i
  simp only [refl, mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, minkowski, Finset.mul_sum]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring

theorem refl_preserves (n : Fin D → ℝ) (hn : minkowski n n ≠ 0) (v w : Fin D → ℝ) :
    minkowski (refl n *ᵥ v) (refl n *ᵥ w) = minkowski v w := by
  rw [refl_mulVec, refl_mulVec, mink_sub_smul_left, mink_sub_smul_right, mink_sub_smul_right,
    mink_comm v n]
  field_simp
  ring

theorem refl_lorentz (n : Fin D → ℝ) (hn : minkowski n n ≠ 0) : IsLorentz (refl n) :=
  lorentz_of_preserves _ (refl_preserves n hn)

theorem refl_det (n : Fin D → ℝ) (hn : minkowski n n ≠ 0) : (refl n).det = -1 := by
  have : refl n = 1 + replicateCol (Fin 1) n * replicateRow (Fin 1)
      (fun j => -(2 / minkowski n n) * (metricSign j * n j)) := by
    ext i j
    simp only [refl, Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      replicateCol_apply, replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    ring
  rw [this]; refine (det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) n _).trans ?_
  have : (fun j => -(2 / minkowski n n) * (metricSign j * n j)) ⬝ᵥ n = -2 := by
    simp only [dotProduct]
    have e : ∑ j, -(2 / minkowski n n) * (metricSign j * n j) * n j = -(2 / minkowski n n) * minkowski n n := by
      unfold minkowski; rw [Finset.mul_sum]; congr 1; funext j; ring
    rw [e]; field_simp
  rw [this]; norm_num

theorem refl_apply_single (n : Fin D → ℝ) (i : Fin D) :
    refl n *ᵥ Pi.single i 1 = Pi.single i 1 - (2 / minkowski n n * (metricSign i * n i)) • n := by
  rw [refl_mulVec, mink_single]

theorem transit_pos [NeZero D] (i1 : Fin D) (h1 : i1.val = 1) (u : Fin D → ℝ) (hu : minkowski u u = 1)
    (hpos : 0 < 1 + u i1) :
    ∃ Λ : Matrix (Fin D) (Fin D) ℝ, IsLorentz Λ ∧ Λ.det = 1 ∧ 0 < Λ 0 0 ∧ Λ *ᵥ Pi.single i1 1 = u := by
  have hs1 : metricSign i1 = 1 := by simp [metricSign, h1]
  have h0ne : (0 : Fin D) ≠ i1 := by intro h; have := congrArg Fin.val h; simp [h1] at this
  set e := (Pi.single i1 (1:ℝ) : Fin D → ℝ)
  have hee : minkowski e e = 1 := by rw [mink_single]; simp [e, hs1]
  set n := u + e
  have hue : minkowski u e = u i1 := by rw [mink_single, hs1, one_mul]
  have hnn : minkowski n n = 2 * (1 + u i1) := by
    simp only [n, minkowski, Pi.add_apply]
    have : ∑ μ, metricSign μ * (u μ + e μ) * (u μ + e μ) = minkowski u u + 2 * minkowski u e + minkowski e e := by
      unfold minkowski; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1; funext μ; ring
    rw [this, hu, hue, hee]; ring
  have hnn0 : minkowski n n ≠ 0 := by rw [hnn]; positivity
  refine ⟨refl n * refl e, ?_, ?_, ?_, ?_⟩
  · apply lorentz_of_preserves
    intro v w
    rw [← mulVec_mulVec, ← mulVec_mulVec, refl_preserves n hnn0, refl_preserves e (by rw [hee]; norm_num)]
  · rw [det_mul, refl_det n hnn0, refl_det e (by rw [hee]; norm_num)]; norm_num
  · have hcol : refl e *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      rw [refl_apply_single]; simp [e, h0ne]
    have : (refl n * refl e) 0 0 = (refl n *ᵥ (refl e *ᵥ Pi.single 0 1)) 0 := by
      rw [mulVec_mulVec]; simp [mulVec, dotProduct, Pi.single_apply]
    rw [this, hcol]
    simp only [refl, mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hs0 : metricSign (0 : Fin D) = -1 := by simp [metricSign]
    rw [hs0, hnn]
    have : 0 < 2 * (1 + u i1) := by positivity
    have : 0 ≤ n 0 * n 0 := mul_self_nonneg _
    have : 0 ≤ 2 / (2 * (1 + u i1)) * n 0 * n 0 := by rw [mul_assoc]; positivity
    nlinarith
  · rw [← mulVec_mulVec, refl_apply_single, hee]
    have h2 : (Pi.single i1 (1:ℝ) : Fin D → ℝ) - (2 / 1 * (metricSign i1 * e i1)) • e = -e := by
      simp only [e, hs1, Pi.single_eq_same]; module
    rw [h2, mulVec_neg, refl_mulVec]
    have : minkowski n e = 1 + u i1 := by
      simp only [n]
      rw [mink_comm, show minkowski e (u + e) = minkowski e u + minkowski e e by
        unfold minkowski; rw [← Finset.sum_add_distrib]; congr 1; funext μ; simp only [Pi.add_apply]; ring]
      rw [mink_comm e u, hue, hee]; ring
    rw [this, hnn]
    have hne : (1 + u i1) ≠ 0 := hpos.ne'
    have : (2 / (2 * (1 + u i1)) * (1 + u i1)) = 1 := by field_simp
    rw [this]; simp only [n]; module

theorem lorentz_mul (A B : Matrix (Fin D) (Fin D) ℝ) (hA : IsLorentz A) (hB : IsLorentz B) :
    IsLorentz (A * B) := by
  unfold IsLorentz at *
  rw [transpose_mul, show Bᵀ * Aᵀ * minkowskiMatrix D * (A * B) = Bᵀ * (Aᵀ * minkowskiMatrix D * A) * B by
    simp only [Matrix.mul_assoc], hA, hB]

theorem sign_ne (j : Fin D) : metricSign j ≠ 0 := by unfold metricSign; split_ifs <;> norm_num

theorem mink_ee (j : Fin D) : minkowski (Pi.single j (1:ℝ)) (Pi.single j 1) = metricSign j := by
  rw [mink_single]; simp

theorem refl_fix (i j : Fin D) (hij : i ≠ j) :
    refl (Pi.single j (1:ℝ)) *ᵥ Pi.single i 1 = Pi.single i 1 := by
  rw [refl_apply_single]; simp [hij]

theorem refl_self (i : Fin D) : refl (Pi.single i (1:ℝ)) *ᵥ Pi.single i 1 = -Pi.single i 1 := by
  rw [refl_apply_single, mink_ee]
  have := sign_ne i
  simp only [Pi.single_eq_same, mul_one]
  rw [show 2 / metricSign i * metricSign i = 2 by field_simp]
  module

theorem transit3 [NeZero D] (hD : 3 ≤ D) (i1 : Fin D) (h1 : i1.val = 1) (u : Fin D → ℝ)
    (hu : minkowski u u = 1) :
    ∃ Λ : Matrix (Fin D) (Fin D) ℝ, IsProperOrthochronous Λ ∧ Λ *ᵥ Pi.single i1 1 = u := by
  by_cases hpos : 0 < 1 + u i1
  · obtain ⟨Λ, h1', h2, h3, h4⟩ := transit_pos i1 h1 u hu hpos
    exact ⟨Λ, ⟨h1', h2, h3⟩, h4⟩
  · have hu' : minkowski (-u) (-u) = 1 := by
      rw [show -u = u - (2:ℝ) • u by module, mink_sub_smul_left, mink_sub_smul_right,
        hu]
      norm_num
    obtain ⟨Λ', h1', h2, h3, h4⟩ := transit_pos i1 h1 (-u) hu' (by simp; linarith)
    set i2 : Fin D := ⟨2, by omega⟩
    have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i2, h1] at this
    have h02 : (0 : Fin D) ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i2] at this
    have h01 : (0 : Fin D) ≠ i1 := by intro h; have := congrArg Fin.val h; simp [h1] at this
    set R := refl (Pi.single i1 (1:ℝ)) * refl (Pi.single i2 1)
    have hRl : IsLorentz R := lorentz_mul _ _ (refl_lorentz _ (by rw [mink_ee]; exact sign_ne _))
      (refl_lorentz _ (by rw [mink_ee]; exact sign_ne _))
    have hRd : R.det = 1 := by
      simp only [R]; rw [det_mul, refl_det _ (by rw [mink_ee]; exact sign_ne _),
        refl_det _ (by rw [mink_ee]; exact sign_ne _)]; norm_num
    have hR0 : R *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      simp only [R]; rw [← mulVec_mulVec, refl_fix _ _ h02, refl_fix _ _ h01]
    have hR1 : R *ᵥ Pi.single i1 1 = -Pi.single i1 1 := by
      simp only [R]; rw [← mulVec_mulVec, refl_fix _ _ h12, refl_self]
    refine ⟨Λ' * R, ⟨lorentz_mul _ _ h1' hRl, by rw [det_mul, h2, hRd]; norm_num, ?_⟩, ?_⟩
    · have : (Λ' * R) 0 0 = (Λ' *ᵥ (R *ᵥ Pi.single 0 1)) 0 := by
        rw [mulVec_mulVec]; simp [mulVec, dotProduct, Pi.single_apply]
      rw [this, hR0]
      simpa [mulVec, dotProduct, Pi.single_apply] using h3
    · rw [← mulVec_mulVec, hR1, mulVec_neg, h4, neg_neg]

theorem transit2 [NeZero D] (i1 : Fin D) (h1 : i1.val = 1) (u : Fin D → ℝ)
    (hu : minkowski u u = 1) :
    ∃ Λ : Matrix (Fin D) (Fin D) ℝ, IsLorentz Λ ∧ Λ *ᵥ Pi.single i1 1 = u := by
  by_cases hpos : 0 < 1 + u i1
  · obtain ⟨Λ, h1', -, -, h4⟩ := transit_pos i1 h1 u hu hpos
    exact ⟨Λ, h1', h4⟩
  · have hu' : minkowski (-u) (-u) = 1 := by
      rw [show -u = u - (2:ℝ) • u by module, mink_sub_smul_left, mink_sub_smul_right, hu]
      norm_num
    obtain ⟨Λ', h1', -, -, h4⟩ := transit_pos i1 h1 (-u) hu' (by simp; linarith)
    refine ⟨Λ' * refl (Pi.single i1 1), lorentz_mul _ _ h1'
      (refl_lorentz _ (by rw [mink_ee]; exact sign_ne _)), ?_⟩
    rw [← mulVec_mulVec, refl_self, mulVec_neg, h4, neg_neg]

theorem g_sq : minkowskiMatrix D * minkowskiMatrix D = 1 := by
  unfold minkowskiMatrix
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i; unfold metricSign; split_ifs <;> norm_num

theorem lorentz_right (Λ : Matrix (Fin D) (Fin D) ℝ) (h : IsLorentz Λ) :
    Λ * minkowskiMatrix D * Λᵀ = minkowskiMatrix D := by
  unfold IsLorentz at h
  have hl : (minkowskiMatrix D * Λᵀ * minkowskiMatrix D) * Λ = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Λᵀ, h, g_sq]
  have hr := mul_eq_one_comm.mp hl
  calc Λ * minkowskiMatrix D * Λᵀ = Λ * (minkowskiMatrix D * Λᵀ * minkowskiMatrix D) * minkowskiMatrix D := by
        simp only [Matrix.mul_assoc, g_sq, Matrix.mul_one]
    _ = minkowskiMatrix D := by rw [hr, Matrix.one_mul]

theorem assemble [NeZero D] (P : Matrix (Fin D) (Fin D) ℝ → Prop) (hP : ∀ Λ, P Λ → IsLorentz Λ)
    (i1 : Fin D) (h1 : i1.val = 1)
    (J : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (htrans : ∀ x y a, IsSpacelike (x - y) → J (x + a) (y + a) = J x y)
    (hcov : ∀ Λ, P Λ → ∀ x y, IsSpacelike (x - y) → J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ)
    (htr : ∀ u : Fin D → ℝ, minkowski u u = 1 → ∃ Λ, P Λ ∧ Λ *ᵥ Pi.single i1 1 = u)
    (hstab : ∀ l : ℝ, 0 < l → ∃ α β : ℝ, J (l • Pi.single i1 1) 0 =
      α • vecMulVec (Pi.single i1 1) (Pi.single i1 1) + β • minkowskiMatrix D) :
    ∃ F G : ℝ → ℝ, ∀ x y, IsSpacelike (x - y) → ∀ μ ν, J x y μ ν = biCurrent D F G (x - y) μ ν := by
  classical
  have hs1 : metricSign i1 = 1 := by simp [metricSign, h1]
  let α : ℝ → ℝ := fun l => if h : 0 < l then (hstab l h).choose else 0
  let β : ℝ → ℝ := fun l => if h : 0 < l then (hstab l h).choose_spec.choose else 0
  have hαβ : ∀ l (h : 0 < l), J (l • Pi.single i1 1) 0 =
      α l • vecMulVec (Pi.single i1 1) (Pi.single i1 1) + β l • minkowskiMatrix D := by
    intro l h
    simp only [α, β, dif_pos h]
    exact (hstab l h).choose_spec.choose_spec
  refine ⟨fun l => -β l * l ^ (2 * D - 2), fun l => α l * l ^ (2 * D - 2), ?_⟩
  intro x y hxy μ ν
  set s := x - y
  have hJ : J x y = J s 0 := by
    have := htrans x y (-y) hxy
    rw [← this]; simp [s, sub_eq_add_neg]
  have hq : 0 < minkowski s s := hxy
  set l := lorentzLength s
  have hl : 0 < l := Real.sqrt_pos.mpr hq
  have hl2 : minkowski s s = l ^ 2 := by simp only [l, lorentzLength]; rw [Real.sq_sqrt hq.le]
  set u := l⁻¹ • s
  have hu : minkowski u u = 1 := by
    have : u = s - (1 - l⁻¹) • s := by simp only [u]; module
    rw [this, mink_sub_smul_left, mink_sub_smul_right, hl2]
    field_simp; ring
  obtain ⟨Λ, hΛP, hΛ⟩ := htr u hu
  have hle : IsSpacelike (l • Pi.single i1 (1:ℝ) - 0) := by
    show 0 < minkowski _ _
    rw [sub_zero, show l • Pi.single i1 (1:ℝ) = Pi.single i1 1 - (1 - l) • Pi.single i1 1 by module,
      mink_sub_smul_left, mink_sub_smul_right, mink_ee, hs1]
    nlinarith
  have hc := hcov Λ hΛP _ _ hle
  rw [mulVec_zero, mulVec_smul, hΛ, hαβ l hl] at hc
  have hsu : l • u = s := by simp only [u, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  rw [hsu] at hc
  rw [hJ, hc]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    lorentz_right Λ (hP Λ hΛP), mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hΛ]
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, minkowskiMatrix,
    diagonal_apply, biCurrent, hl2]
  have hmet : (if μ = ν then metricSign μ else 0) = metric μ ν := rfl
  rw [hmet]
  simp only [u, Pi.smul_apply, smul_eq_mul]
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by have := NeZero.ne D; omega⟩
  rw [show 2 * (n + 1) - 2 = 2 * n by omega, show n + 1 - 1 = n by omega]
  field_simp
  ring

theorem stab2 (J : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hsymm : ∀ x y, IsSpacelike (x - y) → (J x y)ᵀ = J x y)
    (hcov : ∀ Λ : Matrix (Fin 2) (Fin 2) ℝ, IsLorentz Λ → ∀ x y, IsSpacelike (x - y) →
        J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ)
    (l : ℝ) (hl : 0 < l) : ∃ α β : ℝ, J (l • Pi.single 1 1) 0 =
      α • vecMulVec (Pi.single 1 1) (Pi.single 1 1) + β • minkowskiMatrix 2 := by
  have hsp : IsSpacelike (l • Pi.single (1 : Fin 2) (1:ℝ) - 0) := by
    show 0 < minkowski _ _
    simp [minkowski, Fin.sum_univ_two, metricSign]; positivity
  set T := refl (Pi.single (0 : Fin 2) (1:ℝ))
  have hT : IsLorentz T := refl_lorentz _ (by rw [mink_ee]; exact sign_ne _)
  have hc := hcov T hT _ _ hsp
  rw [mulVec_zero, mulVec_smul, refl_fix _ _ (by decide)] at hc
  have hs := hsymm _ _ hsp
  set M := J (l • Pi.single 1 1) 0
  refine ⟨M 1 1 + M 0 0, -M 0 0, ?_⟩
  have h01 : M 0 1 = 0 := by
    have := congrFun (congrFun hc 0) 1
    simp [T, refl, Matrix.mul_apply, Fin.sum_univ_two, minkowski, metricSign, Pi.single_apply] at this
    linarith
  have h10 : M 1 0 = 0 := by
    have := congrFun (congrFun hs 0) 1
    simp at this; rw [this]; exact h01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMatrix, metricSign, vecMulVec_apply, h01, h10]

theorem conj_apply (A M : Matrix (Fin D) (Fin D) ℝ) (p q : Fin D) :
    (A * M * Aᵀ) p q = (fun a => A p a) ⬝ᵥ (M *ᵥ fun b => A q b) := by
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring

theorem boost_cols [NeZero D] (j : Fin D) (hj0 : j ≠ 0) :
    let n : Fin D → ℝ := Pi.single j 2 - Pi.single 0 1
    let B := refl (Pi.single j (1:ℝ)) * refl n
    B *ᵥ Pi.single 0 1 = (5/3 : ℝ) • Pi.single 0 1 + (4/3 : ℝ) • Pi.single j 1 ∧
    B *ᵥ Pi.single j 1 = (4/3 : ℝ) • Pi.single 0 1 + (5/3 : ℝ) • Pi.single j 1 ∧
    (∀ k, k ≠ 0 → k ≠ j → B *ᵥ Pi.single k 1 = Pi.single k 1) ∧
    IsLorentz B ∧ B.det = 1 := by
  intro n B
  have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
  have hsj : metricSign j = 1 := by simp [metricSign, hjv]
  have hs0 : metricSign (0 : Fin D) = -1 := by simp [metricSign]
  have hnn : minkowski n n = 3 := by
    simp only [n, minkowski, Pi.sub_apply, Pi.single_apply]
    rw [Fintype.sum_eq_add j 0 hj0]
    · simp [hj0, Ne.symm hj0, hsj, hs0]; norm_num
    · rintro x ⟨h1, h2⟩; simp [h1, h2]
  have mn : ∀ k, minkowski n (Pi.single k 1) = metricSign k * n k := fun k => mink_single n k
  have hn0 : n 0 = -1 := by simp [n, Ne.symm hj0]
  have hnj : n j = 2 := by simp [n, hj0]
  have hnk : ∀ k, k ≠ 0 → k ≠ j → n k = 0 := by intro k h0 hj; simp [n, h0, hj]
  have hej : minkowski (Pi.single j (1:ℝ)) (Pi.single j 1) ≠ 0 := by rw [mink_ee]; exact sign_ne _
  have key : ∀ v, B *ᵥ v = (v - (2 / 3 * minkowski n v) • n) - (2 * (v - (2 / 3 * minkowski n v) • n) j) • Pi.single j 1 := by
    intro v
    simp only [B]; rw [← mulVec_mulVec, refl_mulVec n, hnn, refl_mulVec, mink_ee, hsj, mink_comm (Pi.single j 1), mink_single, hsj]
    congr 2; ring
  refine ⟨?_, ?_, ?_, lorentz_mul _ _ (refl_lorentz _ hej) (refl_lorentz _ (by rw [hnn]; norm_num)), ?_⟩
  · rw [key, mn, hn0, hs0]
    funext i; by_cases h0 : i = 0 <;> by_cases hj : i = j <;>
      simp [n, Pi.single_apply, h0, hj, hj0, Ne.symm hj0] <;> norm_num
  · rw [key, mn, hnj, hsj]
    funext i; by_cases h0 : i = 0 <;> by_cases hj : i = j <;>
      simp [n, Pi.single_apply, h0, hj, hj0, Ne.symm hj0] <;> norm_num
  · intro k hk0 hkj
    rw [key, mn, hnk k hk0 hkj]
    funext i; by_cases hk : i = k <;> simp [Pi.single_apply, hk, hkj]
  · simp only [B]; rw [det_mul, refl_det _ hej, refl_det _ (by rw [hnn]; norm_num)]; norm_num

theorem entries [NeZero D] (M : Matrix (Fin D) (Fin D) ℝ) (hMs : Mᵀ = M) (j : Fin D) (hj0 : j ≠ 0)
    (hM : M = (refl (Pi.single j (1:ℝ)) * refl (Pi.single j 2 - Pi.single 0 1)) * M *
      (refl (Pi.single j (1:ℝ)) * refl (Pi.single j 2 - Pi.single 0 1))ᵀ) :
    M 0 j = 0 ∧ M j j = -M 0 0 ∧ ∀ k, k ≠ 0 → k ≠ j → M 0 k = 0 ∧ M j k = 0 := by
  obtain ⟨c0, cj, ck, -, -⟩ := boost_cols (D := D) j hj0
  set B := refl (Pi.single j (1:ℝ)) * refl (Pi.single j 2 - Pi.single 0 1)
  have col : ∀ a, B *ᵥ Pi.single a 1 = fun i => B i a := by
    intro a; funext i; simp [mulVec, dotProduct, Pi.single_apply]
  have row0 : (fun a => B 0 a) = (5/3 : ℝ) • Pi.single 0 1 + (4/3 : ℝ) • Pi.single j 1 := by
    funext a
    by_cases h0 : a = 0
    · subst h0; have := congrFun c0 0; rw [col] at this; simpa [Ne.symm hj0] using this
    by_cases hj : a = j
    · subst hj; have := congrFun cj 0; rw [col] at this; simpa [Ne.symm hj0, h0] using this
    · have := congrFun (ck a h0 hj) 0; rw [col] at this; simpa [h0, hj, Ne.symm hj0, Pi.single_apply] using this
  have rowj : (fun a => B j a) = (4/3 : ℝ) • Pi.single 0 1 + (5/3 : ℝ) • Pi.single j 1 := by
    funext a
    by_cases h0 : a = 0
    · subst h0; have := congrFun c0 j; rw [col] at this; simpa [hj0] using this
    by_cases hj : a = j
    · subst hj; have := congrFun cj a; rw [col] at this; simpa [hj0, h0] using this
    · have := congrFun (ck a h0 hj) j; rw [col] at this; simpa [h0, hj, hj0, Pi.single_apply, Ne.symm hj] using this
  have rowk : ∀ k, k ≠ 0 → k ≠ j → (fun a => B k a) = Pi.single k 1 := by
    intro k hk0 hkj; funext a
    by_cases h0 : a = 0
    · subst h0; have := congrFun c0 k; rw [col] at this; simpa [hk0, hkj] using this
    by_cases hj : a = j
    · subst hj; have := congrFun cj k; rw [col] at this; simpa [hk0, hkj, Pi.single_apply, Ne.symm h0] using this
    · have := congrFun (ck a h0 hj) k; rw [col] at this; simpa [Pi.single_apply, eq_comm] using this
  have E : ∀ p q, M p q = (fun a => B p a) ⬝ᵥ (M *ᵥ fun b => B q b) := by
    intro p q; conv_lhs => rw [hM]
    exact conj_apply B M p q
  have sym : ∀ a b, M a b = M b a := fun a b => by
    have := congrFun (congrFun hMs b) a; simpa [transpose_apply] using this
  have e00 := E 0 0; have e0j := E 0 j; have ejj := E j j
  rw [row0] at e00 e0j; rw [rowj] at e0j ejj
  simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, mulVec_single] at e00 e0j ejj
  have s0j := sym 0 j
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · intro k hk0 hkj
    have e0k := E 0 k; have ejk := E j k
    rw [row0, rowk k hk0 hkj] at e0k; rw [rowj, rowk k hk0 hkj] at ejk
    simp [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, mulVec_single] at e0k ejk
    constructor <;> linarith

theorem stab3 [NeZero D] (hD : 3 ≤ D) (i1 : Fin D) (h1 : i1.val = 1)
    (J : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hsymm : ∀ x y, IsSpacelike (x - y) → (J x y)ᵀ = J x y)
    (hcov : ∀ Λ : Matrix (Fin D) (Fin D) ℝ, IsProperOrthochronous Λ → ∀ x y, IsSpacelike (x - y) →
        J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ)
    (l : ℝ) (hl : 0 < l) : ∃ α β : ℝ, J (l • Pi.single i1 1) 0 =
      α • vecMulVec (Pi.single i1 1) (Pi.single i1 1) + β • minkowskiMatrix D := by
  have hs1 : metricSign i1 = 1 := by simp [metricSign, h1]
  have h01 : (0 : Fin D) ≠ i1 := by intro h; have := congrArg Fin.val h; simp [h1] at this
  have hsp : IsSpacelike (l • Pi.single i1 (1:ℝ) - 0) := by
    show 0 < minkowski _ _
    rw [sub_zero, show l • Pi.single i1 (1:ℝ) = Pi.single i1 1 - (1 - l) • Pi.single i1 1 by module,
      mink_sub_smul_left, mink_sub_smul_right, mink_ee, hs1]
    nlinarith
  set M := J (l • Pi.single i1 1) 0
  have hMs : Mᵀ = M := hsymm _ _ hsp
  have sym : ∀ a b, M a b = M b a := fun a b => by
    have := congrFun (congrFun hMs b) a; simpa [transpose_apply] using this
  have E : ∀ j : Fin D, j ≠ 0 → j ≠ i1 →
      M 0 j = 0 ∧ M j j = -M 0 0 ∧ ∀ k, k ≠ 0 → k ≠ j → M 0 k = 0 ∧ M j k = 0 := by
    intro j hj0 hj1
    obtain ⟨c0, cj, ck, hL, hdet⟩ := boost_cols (D := D) j hj0
    apply entries M hMs j hj0
    set B := refl (Pi.single j (1:ℝ)) * refl (Pi.single j 2 - Pi.single 0 1)
    have hB00 : 0 < B 0 0 := by
      have := congrFun c0 0
      have e : (B *ᵥ Pi.single 0 1) 0 = B 0 0 := by simp [mulVec, dotProduct, Pi.single_apply]
      rw [e] at this; rw [this]; simp [Ne.symm hj0]
    have hc := hcov B ⟨hL, hdet, hB00⟩ _ _ hsp
    rw [mulVec_zero, mulVec_smul, ck i1 (Ne.symm h01) (Ne.symm hj1)] at hc
    exact hc
  set j2 : Fin D := ⟨2, by omega⟩
  have hj20 : j2 ≠ 0 := by intro h; have := congrArg Fin.val h; simp [j2] at this
  have hj21 : j2 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [j2, h1] at this
  have M01 : M 0 i1 = 0 := ((E j2 hj20 hj21).2.2 i1 (Ne.symm h01) (Ne.symm hj21)).1
  refine ⟨M i1 i1 + M 0 0, -M 0 0, ?_⟩
  ext μ ν
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, minkowskiMatrix,
    diagonal_apply, Pi.single_apply]
  have hs0 : metricSign (0 : Fin D) = -1 := by simp [metricSign]
  by_cases hμ0 : μ = 0
  · subst hμ0
    by_cases hν0 : ν = 0
    · subst hν0; simp [h01, hs0]
    by_cases hν1 : ν = i1
    · subst hν1; simp [h01, M01]
    · simp [hν0, Ne.symm hν0, h01, (E ν hν0 hν1).1]
  by_cases hμ1 : μ = i1
  · subst hμ1
    by_cases hν0 : ν = 0
    · subst hν0; simp [h01, Ne.symm h01, sym μ 0, M01]
    by_cases hν1 : ν = μ
    · subst hν1; simp [hs1]
    · simp [hν1, Ne.symm hν1, sym μ ν, ((E ν hν0 hν1).2.2 μ hμ0 (Ne.symm hν1)).2]
  · by_cases hν0 : ν = 0
    · subst hν0; simp [hμ0, hμ1, sym μ 0, (E μ hμ0 hμ1).1]
    by_cases hν : ν = μ
    · subst hν
      have hv : ν.val ≠ 0 := fun h => hμ0 (Fin.ext h)
      have : metricSign ν = 1 := by simp [metricSign, hv]
      simp [hμ1, (E ν hμ0 hμ1).2.1, this]
    · simp [hμ1, hν, Ne.symm hν, ((E μ hμ0 hμ1).2.2 ν hν0 hν).2]

end CHPoinc
end

open Matrix
open CasiniHuerta.Current

theorem solution (D : ℕ) [NeZero D] (hD : 2 ≤ D)
    (J : (Fin D → ℝ) → (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (hsymm : ∀ x y, IsSpacelike (x - y) → (J x y)ᵀ = J x y)
    (htrans : ∀ x y a, IsSpacelike (x - y) → J (x + a) (y + a) = J x y) :
    (3 ≤ D →
      (∀ Λ : Matrix (Fin D) (Fin D) ℝ, IsProperOrthochronous Λ → ∀ x y, IsSpacelike (x - y) →
        J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ) →
      ∃ F G : ℝ → ℝ, ∀ x y, IsSpacelike (x - y) → ∀ μ ν, J x y μ ν = biCurrent D F G (x - y) μ ν) ∧
    (D = 2 →
      (∀ Λ : Matrix (Fin D) (Fin D) ℝ, IsLorentz Λ → ∀ x y, IsSpacelike (x - y) →
        J (Λ *ᵥ x) (Λ *ᵥ y) = Λ * J x y * Λᵀ) →
      ∃ F G : ℝ → ℝ, ∀ x y, IsSpacelike (x - y) → ∀ μ ν, J x y μ ν = biCurrent D F G (x - y) μ ν) := by
  refine ⟨fun h3 hcov => ?_, fun h2 hcov => ?_⟩
  · exact CHPoinc.assemble IsProperOrthochronous (fun Λ h => h.1) ⟨1, by omega⟩ rfl J htrans hcov
      (fun u hu => CHPoinc.transit3 h3 ⟨1, by omega⟩ rfl u hu)
      (fun l hl => CHPoinc.stab3 h3 ⟨1, by omega⟩ rfl J hsymm hcov l hl)
  · subst h2
    exact CHPoinc.assemble IsLorentz (fun Λ h => h) 1 rfl J htrans hcov
      (fun u hu => CHPoinc.transit2 1 rfl u hu)
      (fun l hl => CHPoinc.stab2 J hsymm hcov l hl)
