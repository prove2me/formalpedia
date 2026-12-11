-- Prove2me | solution 1 for QAlgorithms.OptimalQLSPPaper.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-11T22:08:53.30607+00:00
-- url     : https://prove2.me/submissions/f20ba3f3-fb9c-4b43-aacb-92164127cc88

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_fb.hex_6a.Def_QAlgorithms_OptimalQLSPPaper_SearchParity

-- ===== part A =====

/-! # Lemma 12, part A: row-structured operators on `Fin R → Fin D` -/

open Matrix

noncomputable section

namespace L12

variable {R D : ℕ}

/-- `⊗_i L_i` on `Fin R → Fin D`. -/
def ptens (L : Fin R → Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin R → Fin D) (Fin R → Fin D) ℂ :=
  Matrix.of fun h g => ∏ i, L i (h i) (g i)

theorem ptens_mul (L L' : Fin R → Matrix (Fin D) (Fin D) ℂ) :
    ptens L * ptens L' = ptens (fun i => L i * L' i) := by
  ext h g
  simp only [ptens, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← Finset.prod_mul_distrib]

theorem ptens_one : ptens (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) = (1 : Matrix (Fin R → Fin D) _ ℂ) := by
  ext h g
  simp only [ptens, Matrix.of_apply, Matrix.one_apply]
  by_cases hg : h = g
  · subst hg; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    rw [if_neg hg]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem ptens_herm (L : Fin R → Matrix (Fin D) (Fin D) ℂ) :
    (ptens L)ᴴ = ptens (fun i => (L i)ᴴ) := by
  ext h g
  simp [ptens, Matrix.conjTranspose_apply, star_prod]

theorem ptens_update_sub (L : Fin R → Matrix (Fin D) (Fin D) ℂ) (i : Fin R)
    (A A' : Matrix (Fin D) (Fin D) ℂ) :
    ptens (Function.update L i A) - ptens (Function.update L i A') =
      ptens (Function.update L i (A - A')) := by
  ext h g
  simp only [ptens, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have : ∀ B : Matrix (Fin D) (Fin D) ℂ,
      ∏ x ∈ Finset.univ.erase i, Function.update L i B x (h x) (g x) =
      ∏ x ∈ Finset.univ.erase i, L x (h x) (g x) := by
    intro B
    refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, this, this]
  simp only [Function.update_self, Matrix.sub_apply]
  ring

/-- Row sums of `ptens`. -/
theorem ptens_rowsum (L : Fin R → Matrix (Fin D) (Fin D) ℂ) (h : Fin R → Fin D) :
    ∑ g, ptens L h g = ∏ i, ∑ a, L i (h i) a := by
  simp only [ptens, Matrix.of_apply]
  rw [Finset.prod_univ_sum]; simp

/-! ### Acting on the first factor of a product register -/

variable {α Q : Type*} [Fintype α] [DecidableEq α] [Fintype Q]

/-- `X ⊗ 1_Q`. -/
def hAct (X : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × Q)) : EuclideanSpace ℂ (α × Q) :=
  WithLp.toLp 2 fun p => ∑ g, X p.1 g * Φ (g, p.2)

theorem hAct_mul (X Y : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × Q)) :
    hAct (X * Y) Φ = hAct X (hAct Y Φ) := by
  ext ⟨h, q⟩
  simp only [hAct, PiLp.toLp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)); ring

theorem hAct_one (Φ : EuclideanSpace ℂ (α × Q)) : hAct (1 : Matrix α α ℂ) Φ = Φ := by
  ext ⟨h, q⟩; simp [hAct, Matrix.one_apply]

theorem hAct_sub (X : Matrix α α ℂ) (Φ Φ' : EuclideanSpace ℂ (α × Q)) :
    hAct X (Φ - Φ') = hAct X Φ - hAct X Φ' := by
  ext ⟨h, q⟩; simp [hAct, mul_sub, Finset.sum_sub_distrib]

theorem hAct_matsub (X Y : Matrix α α ℂ) (Φ : EuclideanSpace ℂ (α × Q)) :
    hAct (X - Y) Φ = hAct X Φ - hAct Y Φ := by
  ext ⟨h, q⟩; simp [hAct, sub_mul, Finset.sum_sub_distrib]

/-- Slice-wise operator bound. -/
theorem hAct_bound (X : Matrix α α ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hX : ∀ v : EuclideanSpace ℂ α, ‖WithLp.toLp 2 (X *ᵥ WithLp.ofLp v)‖ ≤ c * ‖v‖)
    (Φ : EuclideanSpace ℂ (α × Q)) : ‖hAct X Φ‖ ≤ c * ‖Φ‖ := by
  have hsq : ∀ v : EuclideanSpace ℂ α,
      ∑ a, ‖(X *ᵥ WithLp.ofLp v) a‖ ^ 2 ≤ c ^ 2 * ∑ a, ‖v a‖ ^ 2 := by
    intro v
    have h1 := hX v
    have h2 : ‖WithLp.toLp 2 (X *ᵥ WithLp.ofLp v)‖ ^ 2 ≤ (c * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
    simpa using h2
  have key : ‖hAct X Φ‖ ^ 2 ≤ (c * ‖Φ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum (fun q _ => ?_)
    have := hsq (WithLp.toLp 2 fun g => Φ (g, q))
    simpa [hAct, Matrix.mulVec, dotProduct] using this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp key

/-! ### Lifting a one-row bound -/

theorem ptens_update_one_apply (i : Fin R) (K : Matrix (Fin D) (Fin D) ℂ) (h g : Fin R → Fin D) :
    ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) h g =
      if (∀ k, k ≠ i → h k = g k) then K (h i) (g i) else 0 := by
  simp only [ptens, Matrix.of_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  split_ifs with hh
  · rw [Finset.prod_eq_one, mul_one]
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), hh k (Finset.ne_of_mem_erase hk),
      Matrix.one_apply_eq]
  · push Not at hh
    obtain ⟨k, hk, hne⟩ := hh
    rw [Finset.prod_eq_zero (i := k) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩), mul_zero]
    rw [Function.update_of_ne hk, Matrix.one_apply_ne hne]

theorem row_bound (i : Fin R) (K : Matrix (Fin D) (Fin D) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hK : ∀ v : EuclideanSpace ℂ (Fin D), ‖WithLp.toLp 2 (K *ᵥ WithLp.ofLp v)‖ ≤ c * ‖v‖)
    (v : EuclideanSpace ℂ (Fin R → Fin D)) :
    ‖WithLp.toLp 2 (ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) *ᵥ
      WithLp.ofLp v)‖ ≤ c * ‖v‖ := by
  set e := Equiv.piSplitAt i (fun _ : Fin R => Fin D)
  set Φ : EuclideanSpace ℂ (Fin D × ({j // j ≠ i} → Fin D)) := WithLp.toLp 2 fun p => v (e.symm p)
  have hnorm : ∀ w : EuclideanSpace ℂ (Fin R → Fin D),
      ‖w‖ = ‖(WithLp.toLp 2 fun p => w (e.symm p) : EuclideanSpace ℂ (Fin D × ({j // j ≠ i} → Fin D)))‖ := by
    intro w
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  have hact : (WithLp.toLp 2 fun p => (ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) *ᵥ
      WithLp.ofLp v) (e.symm p) : EuclideanSpace ℂ (Fin D × ({j // j ≠ i} → Fin D))) = hAct K Φ := by
    ext ⟨a, r⟩
    simp only [hAct, PiLp.toLp_apply, Matrix.mulVec, dotProduct, ptens_update_one_apply, Φ]
    rw [← Fintype.sum_equiv e.symm (fun p => (if ∀ k, k ≠ i → e.symm (a, r) k = e.symm p k then
        K (e.symm (a, r) i) (e.symm p i) else 0) * v (e.symm p)) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single r]
    · rw [if_pos]
      · simp [e, Equiv.piSplitAt]
      · intro k hk; simp [e, Equiv.piSplitAt, hk]
    · intro r' _ hr'
      rw [if_neg, zero_mul]
      intro hall
      apply hr'
      funext ⟨k, hk⟩
      have := hall k hk
      simp [e, Equiv.piSplitAt, hk] at this
      exact this.symm
    · simp
  rw [hnorm, hact, hnorm v]
  exact hAct_bound K c hc hK Φ

end L12

end

-- ===== part B =====

/-! # Lemma 12, part B: one-row matrices and bounds -/

open Matrix

noncomputable section

namespace L12

variable {D : ℕ}

/-- `mact`. -/
def mv {ι : Type*} [Fintype ι] (K : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (K *ᵥ WithLp.ofLp v)

theorem mv_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (A + B) v = mv A v + mv B v := by
  ext a; simp [mv, Matrix.add_mulVec]

theorem mv_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (A - B) v = mv A v - mv B v := by
  ext a; simp [mv, Matrix.sub_mulVec]

theorem mv_smul {ι : Type*} [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (c • A) v = c • mv A v := by
  ext a; simp [mv, Matrix.smul_mulVec]

theorem mv_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    mv (A * B) v = mv A (mv B v) := by
  ext a; simp [mv, Matrix.mulVec_mulVec]

theorem mv_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℂ ι) :
    mv (1 : Matrix ι ι ℂ) v = v := by
  ext a; simp [mv]

variable (D)

def Pu : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun _ _ => (D : ℂ)⁻¹

def Ej (j : Fin D) : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal (Pi.single j 1)

def zM : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun a => if D / 2 ≤ a.val then -1 else 1

def gM (s : ℝ) : Matrix (Fin D) (Fin D) ℂ := (s : ℂ) • 1 - ((s - 1 : ℝ) : ℂ) • Pu D

def giM (s : ℝ) : Matrix (Fin D) (Fin D) ℂ := ((s⁻¹ : ℝ) : ℂ) • 1 + ((1 - s⁻¹ : ℝ) : ℂ) • Pu D

variable {D}

theorem Pu_mul_Pu (hD : 0 < D) : Pu D * Pu D = Pu D := by
  ext a b
  simp only [Pu, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  field_simp

theorem lin_mul (hD : 0 < D) (a b c d : ℂ) :
    (a • (1 : Matrix (Fin D) (Fin D) ℂ) + b • Pu D) * (c • 1 + d • Pu D) =
      (a * c) • 1 + (a * d + b * c + b * d) • Pu D := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Pu_mul_Pu hD, smul_smul]
  module

theorem gM_eq (s : ℝ) : gM D s = (s : ℂ) • 1 + (-((s - 1 : ℝ) : ℂ)) • Pu D := by
  rw [gM, neg_smul, sub_eq_add_neg]

theorem gM_giM (hD : 0 < D) (s : ℝ) (hs : 0 < s) : gM D s * giM D s = 1 := by
  rw [gM_eq, giM, lin_mul hD]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 : (s : ℂ) * ((s⁻¹ : ℝ) : ℂ) = 1 := by push_cast; field_simp
  have e2 : (s : ℂ) * ((1 - s⁻¹ : ℝ) : ℂ) + -((s - 1 : ℝ) : ℂ) * ((s⁻¹ : ℝ) : ℂ) +
      -((s - 1 : ℝ) : ℂ) * ((1 - s⁻¹ : ℝ) : ℂ) = 0 := by push_cast; field_simp; ring
  rw [e1, e2, one_smul, zero_smul, add_zero]

theorem giM_gM (hD : 0 < D) (s : ℝ) (hs : 0 < s) : giM D s * gM D s = 1 := by
  rw [gM_eq, giM, lin_mul hD]
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by push_cast; field_simp
  have e2 : ((s⁻¹ : ℝ) : ℂ) * -((s - 1 : ℝ) : ℂ) + ((1 - s⁻¹ : ℝ) : ℂ) * (s : ℂ) +
      ((1 - s⁻¹ : ℝ) : ℂ) * -((s - 1 : ℝ) : ℂ) = 0 := by push_cast; field_simp; ring
  rw [e1, e2, one_smul, zero_smul, add_zero]

theorem giM_herm (s : ℝ) : (giM D s)ᴴ = giM D s := by
  ext a b
  by_cases h : a = b
  · subst h; simp [giM, Pu, Matrix.conjTranspose_apply, Complex.conj_ofReal, map_inv₀]
  · have h' : b ≠ a := Ne.symm h
    simp [giM, Pu, Matrix.conjTranspose_apply, Matrix.one_apply, h, h', map_inv₀]

theorem gM_rowsum (hD : 0 < D) (s : ℝ) (x : Fin D) : ∑ a, gM D s x a = 1 := by
  simp only [gM, Pu, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  push_cast; field_simp; ring

theorem Ej_mulVec (j : Fin D) (w : Fin D → ℂ) : Ej D j *ᵥ w = Pi.single j (w j) := by
  funext b
  rw [Ej, Matrix.mulVec_diagonal]
  by_cases h : b = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem Pu_mulVec (w : Fin D → ℂ) : Pu D *ᵥ w = fun _ => (D : ℂ)⁻¹ * ∑ b, w b := by
  funext a; simp [Pu, Matrix.mulVec, dotProduct, Finset.mul_sum]

/-! ### Norm facts -/

theorem norm_sq_sum (v : EuclideanSpace ℂ (Fin D)) : ‖v‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq v

theorem cs_sum (v : EuclideanSpace ℂ (Fin D)) : ‖∑ a, v a‖ ^ 2 ≤ D * ‖v‖ ^ 2 := by
  rw [norm_sq_sum]
  calc ‖∑ a, v a‖ ^ 2 ≤ (∑ a, ‖v a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (Finset.univ : Finset (Fin D)).card * ∑ a, ‖v a‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = D * ∑ a, ‖v a‖ ^ 2 := by simp

theorem le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) (hx : 0 ≤ x) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy two_ne_zero).mp h

theorem Pu_bound (hD : 0 < D) (v : EuclideanSpace ℂ (Fin D)) : ‖mv (Pu D) v‖ ≤ ‖v‖ := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  refine le_of_sq (norm_nonneg _) ?_ (norm_nonneg _)
  rw [norm_sq_sum]
  have : ∀ a, ‖(mv (Pu D) v) a‖ ^ 2 = ‖∑ b, v b‖ ^ 2 / D ^ 2 := by
    intro a
    simp only [mv, Pu, PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ← Finset.mul_sum,
      norm_mul, norm_inv, Complex.norm_natCast]
    field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := cs_sum v
  rw [show (D : ℝ) * (‖∑ b, v b‖ ^ 2 / D ^ 2) = ‖∑ b, v b‖ ^ 2 / D by field_simp]
  rw [div_le_iff₀ hDr]; linarith

theorem PuEj_bound (hD : 0 < D) (j : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (Pu D * Ej D j) v‖ ≤ ‖v‖ / Real.sqrt D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDr.le
  refine le_of_sq (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ (norm_nonneg _)
  rw [div_pow, hsq, norm_sq_sum]
  have : ∀ a, ‖(mv (Pu D * Ej D j) v) a‖ ^ 2 = ‖v j‖ ^ 2 / D ^ 2 := by
    intro a
    simp only [mv, PiLp.toLp_apply, ← Matrix.mulVec_mulVec, Ej_mulVec, Pu_mulVec]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp [norm_mul]; field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hj : ‖v j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_sum]
    exact Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [show (D : ℝ) * (‖v j‖ ^ 2 / D ^ 2) = ‖v j‖ ^ 2 / D by field_simp]
  exact div_le_div_of_nonneg_right hj hDr.le

theorem EjPu_bound (hD : 0 < D) (j : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (Ej D j * Pu D) v‖ ≤ ‖v‖ / Real.sqrt D := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hDr.le
  refine le_of_sq (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ?_ (norm_nonneg _)
  rw [div_pow, hsq, norm_sq_sum]
  have : ∀ a, ‖(mv (Ej D j * Pu D) v) a‖ ^ 2 = if a = j then ‖∑ b, v b‖ ^ 2 / D ^ 2 else 0 := by
    intro a
    simp only [mv, PiLp.toLp_apply, ← Matrix.mulVec_mulVec, Ej_mulVec, Pu_mulVec]
    by_cases h : a = j
    · subst h; simp [norm_mul]; field_simp
    · simp [Pi.single_apply, h]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have := cs_sum v
  rw [div_le_iff₀ (by positivity)]
  calc ‖∑ b, v b‖ ^ 2 ≤ D * ‖v‖ ^ 2 := this
    _ ≤ ‖v‖ ^ 2 / D * D ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ hDr]; nlinarith [sq_nonneg ‖v‖]

theorem zM_bound (v : EuclideanSpace ℂ (Fin D)) : ‖mv (zM D) v‖ ≤ ‖v‖ := by
  refine le_of_sq (norm_nonneg _) ?_ (norm_nonneg _)
  rw [norm_sq_sum, norm_sq_sum]
  refine le_of_eq (Finset.sum_congr rfl (fun a _ => ?_))
  simp only [mv, zM, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  split_ifs <;> simp

theorem giM_bound (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (giM D s) v‖ ≤ ‖v‖ := by
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : 0 ≤ 1 - s⁻¹ := by have := inv_le_one_of_one_le₀ hs; linarith
  rw [giM, mv_add, mv_smul, mv_smul, mv_one]
  calc _ ≤ ‖((s⁻¹ : ℝ) : ℂ) • v‖ + ‖((1 - s⁻¹ : ℝ) : ℂ) • mv (Pu D) v‖ := norm_add_le _ _
    _ ≤ s⁻¹ * ‖v‖ + (1 - s⁻¹) * ‖v‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
          Real.norm_of_nonneg h1]
        gcongr; exact Pu_bound hD v
    _ = ‖v‖ := by ring

/-- `P z P = 0` for even `D`. -/
theorem Pu_zM_Pu (hD : 0 < D) (heven : Even D) : Pu D * zM D * Pu D = 0 := by
  obtain ⟨m, hm⟩ := heven
  have hsum : ∑ a : Fin D, (if D / 2 ≤ a.val then (-1 : ℂ) else 1) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if D / 2 ≤ k then (-1 : ℂ) else 1)]
    have hD2 : D / 2 = m := by omega
    rw [hD2, hm, Finset.sum_range_add]
    have e1 : ∑ k ∈ Finset.range m, (if m ≤ k then (-1 : ℂ) else 1) = m := by
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
      · simp
      · intro k hk; rw [if_neg (by simp at hk; omega)]
    have e2 : ∑ k ∈ Finset.range m, (if m ≤ m + k then (-1 : ℂ) else 1) = -m := by
      simp
    rw [e1, e2]; ring
  ext a b
  simp only [Pu, zM, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Matrix.zero_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e : ∀ i : Fin D, (if D / 2 ≤ i.val then (D : ℂ)⁻¹ * -1 else (D : ℂ)⁻¹ * 1) =
      (D : ℂ)⁻¹ * (if D / 2 ≤ i.val then -1 else 1) := by intro i; split_ifs <;> rfl
  simp only [e]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_zero, zero_mul]

theorem Delta_eq (hD : 0 < D) (s : ℝ) (hs : 0 < s) (j : Fin D) :
    gM D s * Ej D j * giM D s - Ej D j =
      (-((s - 1 : ℝ) : ℂ)) • ((Pu D * Ej D j - Ej D j * Pu D) * giM D s) := by
  have h1 : Ej D j = Ej D j * gM D s * giM D s := by rw [Matrix.mul_assoc, gM_giM hD s hs, Matrix.mul_one]
  conv_lhs => rw [show gM D s * Ej D j * giM D s - Ej D j =
    (gM D s * Ej D j - Ej D j * gM D s) * giM D s by
      rw [Matrix.sub_mul]; conv_rhs => rw [← h1]]
  rw [gM]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_sub]
  module

theorem Delta_bound (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (j : Fin D) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (gM D s * Ej D j * giM D s - Ej D j) v‖ ≤ 2 * (s - 1) / Real.sqrt D * ‖v‖ := by
  rw [Delta_eq hD s (by linarith) j, mv_smul, mv_mul, mv_sub, norm_smul, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  set w := mv (giM D s) v
  have hw : ‖w‖ ≤ ‖v‖ := giM_bound hD s hs v
  have h1 := PuEj_bound hD j w
  have h2 := EjPu_bound hD j w
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  calc (s - 1) * ‖mv (Pu D * Ej D j) w - mv (Ej D j * Pu D) w‖
      ≤ (s - 1) * (‖w‖ / Real.sqrt D + ‖w‖ / Real.sqrt D) := by
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2)) (by linarith)
    _ ≤ (s - 1) * (‖v‖ / Real.sqrt D + ‖v‖ / Real.sqrt D) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        gcongr
    _ = 2 * (s - 1) / Real.sqrt D * ‖v‖ := by ring

theorem Kout_bound (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s) (v : EuclideanSpace ℂ (Fin D)) :
    ‖mv (giM D s * zM D * giM D s) v‖ ≤ 2 / s * ‖v‖ := by
  have hs0 : 0 < s := by linarith
  set a : ℝ := s⁻¹
  set b : ℝ := 1 - s⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr hs0.le
  have hb : 0 ≤ b := by have := inv_le_one_of_one_le₀ hs; simp only [b]; linarith
  have hexp : giM D s * zM D * giM D s =
      ((a * a : ℝ) : ℂ) • zM D + ((a * b : ℝ) : ℂ) • (Pu D * zM D + zM D * Pu D) := by
    have hPzP := Pu_zM_Pu hD heven
    simp only [giM, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hPzP, smul_zero, smul_smul, Matrix.mul_assoc]
    simp only [a, b]
    module
  rw [hexp, mv_add, mv_smul, mv_smul, mv_add, mv_mul, mv_mul]
  have hz := zM_bound (D := D)
  have hP := Pu_bound hD
  calc _ ≤ ‖((a * a : ℝ) : ℂ) • mv (zM D) v‖ +
        ‖((a * b : ℝ) : ℂ) • (mv (Pu D) (mv (zM D) v) + mv (zM D) (mv (Pu D) v))‖ := norm_add_le _ _
    _ ≤ (a * a) * ‖v‖ + (a * b) * (‖v‖ + ‖v‖) := by
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg ha ha), Real.norm_of_nonneg (mul_nonneg ha hb)]
        gcongr
        · exact hz v
        · exact (norm_add_le _ _).trans (add_le_add ((hP _).trans (hz v)) ((hz _).trans (hP v)))
    _ ≤ 2 / s * ‖v‖ := by
        have : a * a + a * b * 2 ≤ 2 / s := by
          simp only [a, b]; field_simp; nlinarith
        nlinarith [norm_nonneg v]

end L12

end

-- ===== part C =====

/-! # Lemma 12, part C: the one-query progress bound -/

open Matrix

noncomputable section

namespace L12

variable {R D : ℕ} {W : Type} [Fintype W] [DecidableEq W]

abbrev Hs (R D : ℕ) := Fin R → Fin D
abbrev Qr (R D : ℕ) (W : Type) := ((Fin R × Fin D) × Bool) × W

/-- The input string of `h`. -/
def yIn (h : Hs R D) : Fin R × Fin D → Bool := fun p => decide (h p.1 = p.2)

/-- Flip the answer bit. -/
def flipQ (q : Qr R D W) : Qr R D W := ((q.1.1, !q.1.2), q.2)

theorem flipQ_invol : Function.Involutive (flipQ (R := R) (D := D) (W := W)) := by
  intro q; simp [flipQ]

def flipQe : Equiv.Perm (Qr R D W) := Function.Involutive.toPerm _ flipQ_invol

/-- The oracle on the joint register. -/
def oAct (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : EuclideanSpace ℂ (Hs R D × Qr R D W) :=
  WithLp.toLp 2 fun p => if p.1 p.2.1.1.1 = p.2.1.1.2 then Φ (p.1, flipQ p.2) else Φ p

/-- Column at `q`. -/
def col (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) (q : Qr R D W) : EuclideanSpace ℂ (Hs R D) :=
  WithLp.toLp 2 fun h => Φ (h, q)

theorem norm_sq_cols (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) :
    ‖Φ‖ ^ 2 = ∑ q, ‖col Φ q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem oAct_norm (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : ‖oAct Φ‖ = ‖Φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  let σ : Equiv.Perm (Qr R D W) :=
    { toFun := fun q => if h q.1.1.1 = q.1.1.2 then flipQ q else q
      invFun := fun q => if h q.1.1.1 = q.1.1.2 then flipQ q else q
      left_inv := fun q => by by_cases hq : h q.1.1.1 = q.1.1.2 <;> simp [hq, flipQ]
      right_inv := fun q => by by_cases hq : h q.1.1.1 = q.1.1.2 <;> simp [hq, flipQ] }
  refine Fintype.sum_equiv σ _ _ (fun q => ?_)
  simp only [oAct, PiLp.toLp_apply, σ, Equiv.coe_fn_mk]
  split_ifs <;> rfl

/-- `E_{i,j}` on inputs: the diagonal `[h_i = j]`. -/
def Eij (i : Fin R) (j : Fin D) : Matrix (Hs R D) (Hs R D) ℂ :=
  ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i (Ej D j))

theorem Eij_mulVec (i : Fin R) (j : Fin D) (v : Hs R D → ℂ) (h : Hs R D) :
    (Eij i j *ᵥ v) h = if h i = j then v h else 0 := by
  simp only [Eij, Matrix.mulVec, dotProduct, ptens_update_one_apply]
  rw [Finset.sum_eq_single h]
  · simp only [Ej, Matrix.diagonal_apply_eq, Pi.single_apply]
    split_ifs <;> simp_all
  · intro g _ hg
    split_ifs with hall
    · have : h i ≠ g i := by
        intro he; apply hg; funext k; by_cases hk : k = i
        · subst hk; exact he.symm
        · exact (hall k hk).symm
      simp [Ej, Matrix.diagonal_apply_ne _ this]
    · simp
  · simp

def Bm (R D : ℕ) (s : ℝ) : Matrix (Hs R D) (Hs R D) ℂ := ptens (fun _ => gM D s)
def Bi (R D : ℕ) (s : ℝ) : Matrix (Hs R D) (Hs R D) ℂ := ptens (fun _ => giM D s)

theorem Bm_Bi (hD : 0 < D) (s : ℝ) (hs : 0 < s) : Bm R D s * Bi R D s = 1 := by
  rw [Bm, Bi, ptens_mul]; simp only [gM_giM hD s hs]; exact ptens_one

theorem Bi_Bm (hD : 0 < D) (s : ℝ) (hs : 0 < s) : Bi R D s * Bm R D s = 1 := by
  rw [Bm, Bi, ptens_mul]; simp only [giM_gM hD s hs]; exact ptens_one

theorem conj_Eij (hD : 0 < D) (s : ℝ) (hs : 0 < s) (i : Fin R) (j : Fin D) :
    Bm R D s * Eij i j * Bi R D s - Eij i j =
      ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i
        (gM D s * Ej D j * giM D s - Ej D j)) := by
  rw [Bm, Bi, Eij, ptens_mul, ptens_mul, ← ptens_update_sub]
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Function.update_of_ne hk, gM_giM hD s hs]

theorem query_step (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (Ψ : EuclideanSpace ℂ (Hs R D × Qr R D W)) :
    ‖hAct (Bm R D s) (oAct Ψ)‖ ≤ (1 + 4 * (s - 1) / Real.sqrt D) * ‖hAct (Bm R D s) Ψ‖ := by
  have hs0 : 0 < s := by linarith
  set Φ := hAct (Bm R D s) Ψ with hΦ
  have hΨ : Ψ = hAct (Bi R D s) Φ := by rw [hΦ, ← hAct_mul, Bi_Bm hD s hs0, hAct_one]
  set δ := 2 * (s - 1) / Real.sqrt D
  have hδ : 0 ≤ δ := by
    have : 0 ≤ s - 1 := by linarith
    positivity
  -- the difference term
  set Dif : EuclideanSpace ℂ (Hs R D × Qr R D W) := WithLp.toLp 2 fun p =>
    ((Bm R D s * Eij p.2.1.1.1 p.2.1.1.2 * Bi R D s - Eij p.2.1.1.1 p.2.1.1.2) *ᵥ
      (fun h => Φ (h, flipQ p.2) - Φ (h, p.2))) p.1
  have hsplit : hAct (Bm R D s) (oAct Ψ) = oAct Φ + Dif := by
    ext ⟨h, q⟩
    obtain ⟨⟨⟨i, j⟩, b⟩, w⟩ := q
    -- `oAct Ψ` as `Ψ + E (Ψ∘flip − Ψ)`
    have e1 : ∀ g : Hs R D, (oAct Ψ) (g, (((i, j), b), w)) =
        Ψ (g, (((i, j), b), w)) + (Eij i j *ᵥ fun g' => Ψ (g', flipQ (((i, j), b), w)) -
          Ψ (g', (((i, j), b), w))) g := by
      intro g
      rw [Eij_mulVec]; simp only [oAct, PiLp.toLp_apply]
      split_ifs <;> ring
    have e2 : (oAct Φ) (h, (((i, j), b), w)) =
        Φ (h, (((i, j), b), w)) + (Eij i j *ᵥ fun g' => Φ (g', flipQ (((i, j), b), w)) -
          Φ (g', (((i, j), b), w))) h := by
      rw [Eij_mulVec]; simp only [oAct, PiLp.toLp_apply]
      split_ifs <;> ring
    have hcol : ∀ q', (fun g' => Ψ (g', q')) = Bi R D s *ᵥ fun g' => Φ (g', q') := by
      intro q'; funext g'; rw [hΨ]; simp [hAct, Matrix.mulVec, dotProduct]
    have hcolΦ : ∀ q', (fun g' => Φ (g', q')) = Bm R D s *ᵥ fun g' => Ψ (g', q') := by
      intro q'; funext g'; rw [hΦ]; simp [hAct, Matrix.mulVec, dotProduct]
    simp only [hAct, PiLp.toLp_apply, PiLp.add_apply, e1, mul_add, Finset.sum_add_distrib]
    rw [e2]
    simp only [Dif, PiLp.toLp_apply]
    have hBΨ : ∑ g, Bm R D s h g * Ψ (g, (((i, j), b), w)) = Φ (h, (((i, j), b), w)) := by
      rw [hΦ]; simp [hAct]
    rw [hBΨ, add_assoc]
    congr 1
    have hBE : ∑ g, Bm R D s h g * (Eij i j *ᵥ fun g' => Ψ (g', flipQ (((i, j), b), w)) -
        Ψ (g', (((i, j), b), w))) g =
        ((Bm R D s * Eij i j) *ᵥ fun g' => Ψ (g', flipQ (((i, j), b), w)) -
          Ψ (g', (((i, j), b), w))) h := by
      rw [← Matrix.mulVec_mulVec]; rfl
    rw [hBE]
    have hdiffΨ : (fun g' => Ψ (g', flipQ (((i, j), b), w)) - Ψ (g', (((i, j), b), w))) =
        Bi R D s *ᵥ fun g' => Φ (g', flipQ (((i, j), b), w)) - Φ (g', (((i, j), b), w)) := by
      rw [show (fun g' => Φ (g', flipQ (((i, j), b), w)) - Φ (g', (((i, j), b), w))) =
        (fun g' => Φ (g', flipQ (((i, j), b), w))) - (fun g' => Φ (g', (((i, j), b), w))) from rfl,
        Matrix.mulVec_sub, ← hcol, ← hcol]; rfl
    rw [hdiffΨ, Matrix.mulVec_mulVec]
    simp only [Pi.sub_apply, Matrix.sub_mulVec]
    ring
  -- bound the difference
  have hDif : ‖Dif‖ ≤ 2 * δ * ‖Φ‖ := by
    have hcolD : ∀ q, ‖col Dif q‖ ≤ δ * (‖col Φ (flipQ q)‖ + ‖col Φ q‖) := by
      intro q
      have hc : col Dif q = mv (Bm R D s * Eij q.1.1.1 q.1.1.2 * Bi R D s - Eij q.1.1.1 q.1.1.2)
          (col Φ (flipQ q) - col Φ q) := by
        ext h; simp [col, Dif, mv]; rfl
      rw [hc, conj_Eij hD s hs0]
      refine (row_bound _ _ δ hδ (Delta_bound hD s hs _) _).trans ?_
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hδ
    have hsq : ‖Dif‖ ^ 2 ≤ (2 * δ * ‖Φ‖) ^ 2 := by
      rw [norm_sq_cols, mul_pow, norm_sq_cols, Finset.mul_sum]
      have hflip : ∑ q, ‖col Φ (flipQ q)‖ ^ 2 = ∑ q, ‖col Φ q‖ ^ 2 :=
        Fintype.sum_equiv flipQe _ _ (fun _ => rfl)
      calc ∑ q, ‖col Dif q‖ ^ 2 ≤ ∑ q, δ ^ 2 * (2 * ‖col Φ (flipQ q)‖ ^ 2 + 2 * ‖col Φ q‖ ^ 2) := by
            refine Finset.sum_le_sum (fun q _ => ?_)
            have h1 := hcolD q
            have h2 : ‖col Dif q‖ ^ 2 ≤ (δ * (‖col Φ (flipQ q)‖ + ‖col Φ q‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
            nlinarith [sq_nonneg (‖col Φ (flipQ q)‖ - ‖col Φ q‖), sq_nonneg δ]
        _ = ∑ q, (2 * δ) ^ 2 * ‖col Φ q‖ ^ 2 := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hflip]
            ring
    exact le_of_sq (by positivity) hsq (norm_nonneg _)
  rw [hsplit]
  calc ‖oAct Φ + Dif‖ ≤ ‖oAct Φ‖ + ‖Dif‖ := norm_add_le _ _
    _ ≤ ‖Φ‖ + 2 * δ * ‖Φ‖ := by rw [oAct_norm]; linarith
    _ = (1 + 4 * (s - 1) / Real.sqrt D) * ‖Φ‖ := by simp only [δ]; ring

end L12

end

-- ===== part D =====

/-! # Lemma 12, part D: R-fold output bound and the algorithm -/

open Matrix

noncomputable section

namespace L12

variable {R D : ℕ}

theorem ptens_pow_bound (K : Matrix (Fin D) (Fin D) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (hK : ∀ v : EuclideanSpace ℂ (Fin D), ‖mv K v‖ ≤ c * ‖v‖) (v : EuclideanSpace ℂ (Fin R → Fin D)) :
    ‖mv (ptens (fun _ : Fin R => K)) v‖ ≤ c ^ R * ‖v‖ := by
  classical
  have key : ∀ S : Finset (Fin R), ∀ v : EuclideanSpace ℂ (Fin R → Fin D),
      ‖mv (ptens (fun i => if i ∈ S then K else 1)) v‖ ≤ c ^ S.card * ‖v‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro v; simp [ptens_one, mv_one]
    | insert i S hi ih =>
      intro v
      have e : ptens (fun k => if k ∈ insert i S then K else 1) =
          ptens (Function.update (fun _ => (1 : Matrix (Fin D) (Fin D) ℂ)) i K) *
            ptens (fun k => if k ∈ S then K else 1) := by
        rw [ptens_mul]; congr 1; funext k
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [Function.update_of_ne hk, hk]
      rw [e, mv_mul, Finset.card_insert_of_notMem hi, pow_succ]
      calc _ ≤ c * ‖mv (ptens fun k => if k ∈ S then K else 1) v‖ := row_bound i K c hc hK _
        _ ≤ c * (c ^ S.card * ‖v‖) := mul_le_mul_of_nonneg_left (ih v) hc
        _ = c ^ S.card * c * ‖v‖ := by ring
  have := key Finset.univ v
  simpa using this

/-! ### Joint states -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Apply `U` to the algorithm register. -/
def qAct (U : Matrix (Qr R D W) (Qr R D W) ℂ) (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) :
    EuclideanSpace ℂ (Hs R D × Qr R D W) :=
  WithLp.toLp 2 fun p => ∑ q, U p.2 q * Φ (p.1, q)

theorem hAct_qAct (X : Matrix (Hs R D) (Hs R D) ℂ) (U : Matrix (Qr R D W) (Qr R D W) ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : hAct X (qAct U Φ) = qAct U (hAct X Φ) := by
  ext ⟨h, q⟩
  simp only [hAct, qAct, PiLp.toLp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => ?_)); ring

theorem unit_dot (U : Matrix (Qr R D W) (Qr R D W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (v : Qr R D W → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU; simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, Matrix.one_mulVec]

theorem sum_normsq_eq_dot {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem qAct_norm (U : Matrix (Qr R D W) (Qr R D W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (Φ : EuclideanSpace ℂ (Hs R D × Qr R D W)) : ‖qAct U Φ‖ = ‖Φ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  have := unit_dot U hU (fun q => Φ (h, q))
  rw [← sum_normsq_eq_dot, ← sum_normsq_eq_dot] at this
  have := congrArg Complex.re this
  simp only [Complex.ofReal_re] at this
  simpa [qAct, Matrix.mulVec, dotProduct] using this

end L12

end

-- ===== part E =====

/-! # Lemma 12, part E: the algorithm, the encoding, and the theorem -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper

noncomputable section

namespace L12

variable {R D : ℕ} {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}

/-! ### Encoding -/

theorem yIn_mem (h : Hs R D) : yIn h ∈ frdDomain R D := by
  simp only [frdDomain, lrDomain, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  have : (Finset.univ.filter fun j : Fin D => yIn h (i, j) = true) = {h i} := by
    ext j; simp [yIn, eq_comm]
  rw [this, Finset.card_singleton]

theorem lr_eq (h : Hs R D) (i : Fin R) :
    lrValue (fun j => yIn h (i, j)) = decide (D / 2 ≤ (h i).val) := by
  simp only [lrValue, yIn, decide_eq_true_eq]
  congr 1
  apply propext
  constructor
  · rintro ⟨j, hj, hle⟩; rw [hj]; exact hle
  · intro hle; exact ⟨h i, rfl, hle⟩

theorem sign_foldl {α : Type*} (p : α → Bool) (l : List α) (b : Bool) :
    (if l.foldl (fun acc i => xor acc (p i)) b then (-1 : ℂ) else 1) =
      (if b then (-1 : ℂ) else 1) * (l.map fun i => if p i then (-1 : ℂ) else 1).prod := by
  induction l generalizing b with
  | nil => cases b <;> simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    simp only [List.map_cons, List.prod_cons]
    cases b <;> cases p x <;> simp

def chi (h : Hs R D) : ℂ := ∏ i, if D / 2 ≤ (h i).val then (-1 : ℂ) else 1

theorem frd_sign (h : Hs R D) : (if frdValue (yIn h) then (-1 : ℂ) else 1) = chi h := by
  rw [frdValue, sign_foldl, chi, Fin.prod_univ_def]
  simp only [Bool.false_eq_true, ite_false, one_mul, lr_eq, decide_eq_true_eq]

/-! ### Joint state of the algorithm -/

def Psi (A : QueryAlg (Fin R × Fin D) Bool W T) (t : Fin (T + 1)) :
    EuclideanSpace ℂ (Hs R D × Qr R D W) :=
  WithLp.toLp 2 fun p => (A.stateAt (xorOracle (yIn p.1)) t) p.2

theorem xor_kron (y : Fin R × Fin D → Bool) (ψ : EuclideanSpace ℂ (Qr R D W)) (q : Qr R D W) :
    (act (Matrix.kronecker (xorOracle y) (1 : Matrix W W ℂ)) ψ) q = ψ ((q.1.1, q.1.2 + y q.1.1), q.2) := by
  obtain ⟨⟨a, b⟩, w⟩ := q
  simp only [act, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single ((a, b + y a), w)]
  · have hb : ∀ b c : Bool, b = b + c + c := by decide
    simp [Matrix.kronecker, Matrix.kroneckerMap_apply, xorOracle, ← hb]
  · intro p _ hp
    obtain ⟨⟨a', b'⟩, w'⟩ := p
    simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, xorOracle, Matrix.of_apply, Matrix.one_apply]
    have hb : ∀ b c : Bool, b + c + c = b := by decide
    by_cases h1 : a = a' ∧ b = b' + y a'
    · by_cases h2 : w = w'
      · exfalso; apply hp; obtain ⟨rfl, rfl⟩ := h1; subst h2; simp [hb]
      · simp [h2]
    · simp [h1]
  · simp

theorem Psi_zero (A : QueryAlg (Fin R × Fin D) Bool W T) :
    Psi A 0 = WithLp.toLp 2 fun p => (act (A.U 0 : Matrix _ _ ℂ) A.start) p.2 := by
  ext p; simp [Psi, QueryAlg.stateAt]

theorem stateAt_succ (A : QueryAlg (Fin R × Fin D) Bool W T)
    (O : Matrix ((Fin R × Fin D) × Bool) ((Fin R × Fin D) × Bool) ℂ) (t : Fin T) :
    A.stateAt O t.succ = act (A.U t.succ : Matrix _ _ ℂ)
      (act (Matrix.kronecker O (1 : Matrix W W ℂ)) (A.stateAt O t.castSucc)) := by
  unfold QueryAlg.stateAt; rw [Fin.induction_succ]

theorem Psi_succ (A : QueryAlg (Fin R × Fin D) Bool W T) (t : Fin T) :
    Psi A t.succ = qAct (A.U t.succ : Matrix _ _ ℂ) (oAct (Psi A t.castSucc)) := by
  ext ⟨h, q⟩
  have e := stateAt_succ A (xorOracle (yIn h)) t
  have hx := xor_kron (yIn h) (A.stateAt (xorOracle (yIn h)) t.castSucc)
  simp only [Psi, PiLp.toLp_apply, e, qAct]
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun q' _ => ?_)
  congr 1
  have hq := hx q'
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] at hq
  rw [hq]
  obtain ⟨⟨⟨i, j⟩, b⟩, w⟩ := q'
  simp only [oAct, WithLp.ofLp_toLp, yIn, flipQ]
  have hbt : ∀ b : Bool, b + true = !b := by decide
  have hbf : ∀ b : Bool, b + false = b := by decide
  by_cases hij : h i = j <;> simp [hij, hbt, hbf]

theorem unit_norm (U : Matrix (Qr R D W) (Qr R D W) ℂ) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (v : EuclideanSpace ℂ (Qr R D W)) : ‖act U v‖ = ‖v‖ := by
  have h := unit_dot U hU (WithLp.ofLp v)
  rw [← sum_normsq_eq_dot, ← sum_normsq_eq_dot] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re] at h2
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1

theorem Psi_norm (A : QueryAlg (Fin R × Fin D) Bool W T) (t : Fin (T + 1)) :
    ‖Psi A t‖ ^ 2 = (D : ℝ) ^ R := by
  induction t using Fin.induction with
  | zero =>
    have h1 := unit_norm _ (A.U 0).2 A.start
    rw [A.start_unit] at h1
    have h2 : ∑ x, ‖(act (A.U 0 : Matrix _ _ ℂ) A.start) x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, h1]; simp
    rw [Psi_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [WithLp.ofLp_toLp, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  | succ t ih =>
    rw [Psi_succ, qAct_norm _ (A.U t.succ).2, oAct_norm, ih]

theorem progress (hD : 0 < D) (s : ℝ) (hs : 1 ≤ s) (A : QueryAlg (Fin R × Fin D) Bool W T)
    (t : Fin (T + 1)) :
    ‖hAct (Bm R D s) (Psi A t)‖ ≤ (1 + 4 * (s - 1) / Real.sqrt D) ^ (t : ℕ) * Real.sqrt ((D : ℝ) ^ R) := by
  have hx : 0 ≤ 4 * (s - 1) / Real.sqrt D := by
    have : 0 ≤ s - 1 := by linarith
    positivity
  induction t using Fin.induction with
  | zero =>
    have e : hAct (Bm R D s) (Psi A 0) = Psi A 0 := by
      rw [Psi_zero]; ext ⟨h, q⟩
      simp only [hAct, PiLp.toLp_apply, ← Finset.sum_mul]
      rw [Bm, ptens_rowsum]; simp [gM_rowsum hD]
    rw [e, ← Real.sqrt_sq (norm_nonneg _), Psi_norm]; simp
  | succ t ih =>
    rw [Psi_succ, hAct_qAct, qAct_norm _ (A.U t.succ).2]
    refine (query_step hD s hs _).trans ?_
    rw [Fin.val_succ, pow_succ]
    calc _ ≤ (1 + 4 * (s - 1) / Real.sqrt D) *
          ((1 + 4 * (s - 1) / Real.sqrt D) ^ (t.castSucc : ℕ) * Real.sqrt ((D : ℝ) ^ R)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = _ := by simp only [Fin.val_castSucc]; ring

end L12

end

-- ===== part F =====

/-! # Lemma 12, part F: bias bounds and the theorem -/

open Matrix QAlgorithms QAlgorithms.OptimalQLSPPaper

noncomputable section

namespace L12

variable {R D : ℕ} {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}

def chiR (h : Hs R D) : ℝ := ∏ i, if D / 2 ≤ (h i).val then (-1 : ℝ) else 1

theorem frd_signR (h : Hs R D) : (if frdValue (yIn h) then (-1 : ℝ) else 1) = chiR h := by
  have := frd_sign h
  apply Complex.ofReal_injective
  rw [chiR, Complex.ofReal_prod]
  convert this using 1
  · split_ifs <;> simp
  · rw [chi]; refine Finset.prod_congr rfl (fun i _ => ?_); split_ifs <;> simp

theorem ptens_diag (d : Fin D → ℂ) :
    ptens (fun _ : Fin R => Matrix.diagonal d) = Matrix.diagonal (fun h => ∏ i, d (h i)) := by
  ext h g
  simp only [ptens, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hg : h = g
  · subst hg; simp
  · rw [if_neg hg]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem cs_dot {ι : Type*} [Fintype ι] (u w : EuclideanSpace ℂ ι) :
    ‖star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp w‖ ≤ ‖u‖ * ‖w‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) u w
  have e : inner ℂ u w = star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp w := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rwa [e] at h

/-- Column bound for the parity bias. -/
theorem col_bias (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s)
    (u : EuclideanSpace ℂ (Hs R D)) :
    |∑ h, chiR h * ‖(mv (Bi R D s) u) h‖ ^ 2| ≤ (2 / s) ^ R * ‖u‖ ^ 2 := by
  set K := ptens (fun _ : Fin R => giM D s * zM D * giM D s)
  have hK : K = (Bi R D s)ᴴ * ptens (fun _ : Fin R => zM D) * Bi R D s := by
    rw [Bi, ptens_herm, ptens_mul, ptens_mul]; simp only [giM_herm]; rfl
  have hZ : ptens (fun _ : Fin R => zM D) = Matrix.diagonal (fun h => ((chiR h : ℝ) : ℂ)) := by
    rw [zM, ptens_diag]; congr 1; funext h; rw [chiR, Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_); split_ifs <;> simp
  set v := mv (Bi R D s) u
  have e : ((∑ h, chiR h * ‖v h‖ ^ 2 : ℝ) : ℂ) = star (WithLp.ofLp u) ⬝ᵥ (K *ᵥ WithLp.ofLp u) := by
    rw [hK, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hZ]
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal]
    push_cast
    refine Finset.sum_congr rfl (fun h _ => ?_)
    have : ((‖v h‖ ^ 2 : ℝ) : ℂ) = star (v h) * v h := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast at this
    rw [this]; simp only [v, mv, WithLp.ofLp_toLp]; ring
  have hKb : ‖mv K u‖ ≤ (2 / s) ^ R * ‖u‖ :=
    ptens_pow_bound _ (2 / s) (by positivity) (Kout_bound hD heven s hs) u
  calc |∑ h, chiR h * ‖v h‖ ^ 2| = ‖((∑ h, chiR h * ‖v h‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp (mv K u)‖ := by rw [e]; rfl
    _ ≤ ‖u‖ * ‖mv K u‖ := cs_dot _ _
    _ ≤ ‖u‖ * ((2 / s) ^ R * ‖u‖) := mul_le_mul_of_nonneg_left hKb (norm_nonneg _)
    _ = (2 / s) ^ R * ‖u‖ ^ 2 := by ring

theorem bias_upper (hD : 0 < D) (heven : Even D) (s : ℝ) (hs : 1 ≤ s)
    (Ψ : EuclideanSpace ℂ (Hs R D × Qr R D W)) (m : Qr R D W → ℝ) (hm : ∀ q, m q = 1 ∨ m q = -1) :
    ∑ h, ∑ q, chiR h * m q * ‖Ψ (h, q)‖ ^ 2 ≤ (2 / s) ^ R * ‖hAct (Bm R D s) Ψ‖ ^ 2 := by
  have hs0 : 0 < s := by linarith
  set Φ := hAct (Bm R D s) Ψ
  have hΨ : Ψ = hAct (Bi R D s) Φ := by rw [← hAct_mul, Bi_Bm hD s hs0, hAct_one]
  have hcol : ∀ q, (fun h => Ψ (h, q)) = fun h => (mv (Bi R D s) (col Φ q)) h := by
    intro q; funext h; rw [hΨ]; simp [hAct, mv, col, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, norm_sq_cols, Finset.mul_sum]
  refine Finset.sum_le_sum (fun q _ => ?_)
  have hq := congrFun (hcol q)
  have e : ∑ h, chiR h * m q * ‖Ψ (h, q)‖ ^ 2 =
      m q * ∑ h, chiR h * ‖(mv (Bi R D s) (col Φ q)) h‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun h _ => ?_); rw [hq h]; ring
  rw [e]
  have hb := col_bias hD heven s hs (col Φ q)
  rcases hm q with h1 | h1 <;> rw [h1]
  · linarith [le_abs_self (∑ h, chiR (R := R) (D := D) h * ‖(mv (Bi R D s) (col Φ q)) h‖ ^ 2)]
  · linarith [neg_abs_le (∑ h, chiR (R := R) (D := D) h * ‖(mv (Bi R D s) (col Φ q)) h‖ ^ 2)]

def mq (out : Qr R D W → Bool) (q : Qr R D W) : ℝ := if out q then -1 else 1

theorem bias_lower (A : QueryAlg (Fin R × Fin D) Bool W T) (out : Qr R D W → Bool) (c : ℝ)
    (hcomp : A.ComputesWithError out (frdDomain R D) frdValue (1 / 2 - c ^ R)) :
    2 * c ^ R * (D : ℝ) ^ R ≤ ∑ h, ∑ q, chiR h * mq out q * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 := by
  have hN := Psi_norm A (Fin.last T)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at hN
  have per : ∀ h : Hs R D, 1 + 2 * c ^ R - ∑ q, ‖Psi A (Fin.last T) (h, q)‖ ^ 2 ≤
      ∑ q, chiR h * mq out q * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 := by
    intro h
    have hc := hcomp (yIn h) (yIn_mem h)
    simp only [QueryAlg.outputProb, probEvent, prob, QueryAlg.finalState, ket,
      EuclideanSpace.inner_single_left, map_one, one_mul] at hc
    set F := frdValue (yIn h)
    have hchi : chiR h = if F then -1 else 1 := (frd_signR h).symm
    have hterm : ∀ q, chiR h * mq out q * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 =
        (if out q = F then 2 * ‖Psi A (Fin.last T) (h, q)‖ ^ 2 else 0) -
          ‖Psi A (Fin.last T) (h, q)‖ ^ 2 := by
      intro q; rw [hchi, mq]; cases F <;> cases out q <;> simp <;> ring
    simp only [hterm, Finset.sum_sub_distrib]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have : ∑ q ∈ Finset.univ.filter (fun q => out q = F), ‖Psi A (Fin.last T) (h, q)‖ ^ 2 =
        ∑ z ∈ Finset.univ.filter (fun z => out z = F),
          ‖(A.stateAt (xorOracle (yIn h)) (Fin.last T)) z‖ ^ 2 := rfl
    rw [this]
    linarith
  calc 2 * c ^ R * (D : ℝ) ^ R = ∑ h : Hs R D, (1 + 2 * c ^ R) - (D : ℝ) ^ R := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring
    _ = ∑ h : Hs R D, (1 + 2 * c ^ R - ∑ q, ‖Psi A (Fin.last T) (h, q)‖ ^ 2) := by
        rw [Finset.sum_sub_distrib, hN]
    _ ≤ _ := Finset.sum_le_sum (fun h _ => per h)

theorem main_bound (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) (R D : ℕ) (hR : 0 < R) (hD2 : 2 ≤ D)
    (heven : Even D) (W : Type) [Fintype W] [DecidableEq W] (T : ℕ)
    (A : QueryAlg (Fin R × Fin D) Bool W T) (out : ((Fin R × Fin D) × Bool) × W → Bool)
    (hcomp : A.ComputesWithError out (frdDomain R D) frdValue (1 / 2 - c ^ R)) :
    c * Real.log 2 / 32 * R * Real.sqrt D ≤ T := by
  have hD : 0 < D := by omega
  set s : ℝ := 4 / c with hs_def
  have hs8 : 8 ≤ s := by rw [hs_def, le_div_iff₀ hc0]; linarith
  have hs1 : 1 ≤ s := by linarith
  set x : ℝ := 4 * (s - 1) / Real.sqrt D
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hx0 : 0 ≤ x := by have : 0 ≤ s - 1 := by linarith
                         positivity
  set N : ℝ := (D : ℝ) ^ R
  have hN : 0 < N := by positivity
  have hlo := bias_lower A out c hcomp
  have hup := bias_upper hD heven s hs1 (Psi A (Fin.last T)) (mq out)
    (fun q => by unfold mq; split_ifs <;> simp)
  have hprog := progress hD s hs1 A (Fin.last T)
  simp only [Fin.val_last] at hprog
  have hsq : ‖hAct (Bm R D s) (Psi A (Fin.last T))‖ ^ 2 ≤ (1 + x) ^ (2 * T) * N := by
    have := pow_le_pow_left₀ (norm_nonneg _) hprog 2
    rw [mul_pow, Real.sq_sqrt hN.le, ← pow_mul, mul_comm T 2] at this
    exact this
  have h2s : 2 / s = c / 2 := by rw [hs_def]; field_simp; ring
  -- 2 c^R N ≤ (c/2)^R (1+x)^{2T} N
  have key : 2 * c ^ R * N ≤ (c / 2) ^ R * ((1 + x) ^ (2 * T) * N) := by
    have := hlo.trans hup
    rw [h2s] at this
    exact this.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have key2 : 2 * 2 ^ R ≤ (1 + x) ^ (2 * T) := by
    have k1 : 2 * c ^ R ≤ (c / 2) ^ R * (1 + x) ^ (2 * T) := by
      rw [← mul_assoc] at key; exact le_of_mul_le_mul_right key hN
    have e : 2 * c ^ R = (c / 2) ^ R * (2 * 2 ^ R) := by rw [div_pow]; field_simp
    rw [e] at k1
    exact le_of_mul_le_mul_left k1 (by positivity)
  -- take logs
  have hlog : ((R : ℝ) + 1) * Real.log 2 ≤ 2 * T * x := by
    have h1 : Real.log (2 * 2 ^ R) ≤ Real.log ((1 + x) ^ (2 * T)) :=
      Real.log_le_log (by positivity) key2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log (1 + x) ≤ x := by
      have := Real.add_one_le_exp x
      calc Real.log (1 + x) ≤ Real.log (Real.exp x) := Real.log_le_log (by linarith) (by linarith)
        _ = x := Real.log_exp x
    push_cast at h1
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + x by linarith)]
  have hxle : x ≤ 16 / (c * Real.sqrt D) := by
    simp only [x]
    rw [div_le_div_iff₀ hsD (by positivity), hs_def]
    have : 4 * (4 / c - 1) * (c * Real.sqrt D) = (16 - 4 * c) * Real.sqrt D := by field_simp; ring
    rw [this]; nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT : ((R : ℝ) + 1) * Real.log 2 ≤ 2 * T * (16 / (c * Real.sqrt D)) :=
    hlog.trans (mul_le_mul_of_nonneg_left hxle (by positivity))
  have : c * Real.log 2 / 32 * R * Real.sqrt D ≤ c * Real.log 2 / 32 * ((R : ℝ) + 1) * Real.sqrt D := by
    gcongr; linarith
  refine this.trans ?_
  have e : 2 * (T : ℝ) * (16 / (c * Real.sqrt D)) = 32 * T / (c * Real.sqrt D) := by ring
  rw [e, le_div_iff₀ (by positivity)] at hT
  have : c * Real.log 2 / 32 * ((R : ℝ) + 1) * Real.sqrt D =
      ((R : ℝ) + 1) * Real.log 2 * (c * Real.sqrt D) / 32 := by ring
  rw [this, div_le_iff₀ (by norm_num)]
  linarith

end L12

end

open scoped Matrix

open QAlgorithms QAlgorithms.OptimalQLSPPaper in
theorem solution (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R D : ℕ), 0 < R → 2 ≤ D → Even D →
      ∀ (W : Type) [Fintype W] [DecidableEq W] (T : ℕ)
        (A : QueryAlg (Fin R × Fin D) Bool W T) (out : ((Fin R × Fin D) × Bool) × W → Bool),
        A.ComputesWithError out (frdDomain R D) frdValue (1 / 2 - c ^ R) →
          C * R * Real.sqrt D ≤ T :=
  ⟨c * Real.log 2 / 32, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
    fun R D hR hD2 he W _ _ T A out h => L12.main_bound c hc0 hc R D hR hD2 he W T A out h⟩
