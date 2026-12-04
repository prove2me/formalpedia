-- Prove2me | solution 1 for VecBalPoly.proposition_4_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:56:17.12239+00:00
-- url     : https://prove2.me/submissions/7f7ec720-e0db-4e02-b10d-50ecfc909677

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L
import Definitions.hex_78.hex_4c.Def_VecBalPoly_Phi
import Theorems.hex_6b.hex_ad.Thm_VecBalPoly_lemma_4_1
import Theorems.hex_9b.hex_77.Thm_VecBalPoly_lemma_4_2
import Theorems.hex_f5.hex_9b.Thm_VecBalPoly_lemma_4_3
import Theorems.hex_9e.hex_fc.Thm_VecBalPoly_lemma_4_4
import Theorems.hex_49.hex_8b.Thm_VecBalPoly_eq_4_5

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Static

open Matrix VecBalPoly

variable {m n : ℕ}

/-! ### Generic facts on quadratic forms restricted to a coordinate set -/

/-- unit vectors supported on `V` -/
def sph (V : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {v | (∀ j, j ∉ V → v j = 0) ∧ ∑ j, v j ^ 2 = 1}

lemma isCompact_sph (V : Finset (Fin n)) : IsCompact (sph V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : sph V = (⋂ j, ⋂ _ : j ∉ V, {v : Fin n → ℝ | v j = 0}) ∩
        {v | ∑ j, v j ^ 2 = 1} := by
      ext v; simp [sph]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : v j ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 h1

lemma single_mem_sph {V : Finset (Fin n)} {j : Fin n} (hj : j ∈ V) :
    (Pi.single j 1 : Fin n → ℝ) ∈ sph V := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne]; rintro rfl; exact hk hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

lemma quad_smul (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) :
    (a • z) ⬝ᵥ (Q *ᵥ (a • z)) = a ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- If `vᵀQv ≤ c` on the unit sphere of `V`, then `zᵀQz ≤ c‖z‖²` on all vectors supported on `V`. -/
lemma quad_le_of_sph (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (c : ℝ)
    (h : ∀ v ∈ sph V, v ⬝ᵥ (Q *ᵥ v) ≤ c) (z : Fin n → ℝ) (hz : ∀ j, j ∉ V → z j = 0) :
    z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2 := by
  set S := ∑ j, z j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · have : z = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1
        (hS ▸ h0.symm) j (Finset.mem_univ j)
      simpa using this
    rw [this, ← h0]; simp
  · set a := (Real.sqrt S)⁻¹ with ha
    have ha2 : a ^ 2 = S⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hS0]
    have hmem : a • z ∈ sph V := by
      refine ⟨fun j hj => by simp [hz j hj], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← hS, ha2, inv_mul_cancel₀ hpos.ne']
    have := h _ hmem
    rw [quad_smul, ha2, inv_mul_le_iff₀ hpos] at this
    linarith [mul_comm S c]

lemma dot_quad (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = ∑ j, ∑ k, x j * (Q j k * y k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]

/-- A form with nonnegative entries on `V × V` has a nonnegative maximiser on the unit sphere. -/
lemma exists_max_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (hV : V.Nonempty)
    (hQ : ∀ j ∈ V, ∀ k ∈ V, 0 ≤ Q j k) :
    ∃ v ∈ sph V, (∀ j, 0 ≤ v j) ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ (v ⬝ᵥ (Q *ᵥ v)) * ∑ j, z j ^ 2 := by
  obtain ⟨j0, hj0⟩ := hV
  have hcont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dot_quad]; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_sph V).exists_isMaxOn ⟨_, single_mem_sph hj0⟩
    hcont.continuousOn
  set a : Fin n → ℝ := fun j => |v j| with ha
  have hamem : a ∈ sph V := by
    refine ⟨fun j hj => by simp [ha, hv.1 j hj], ?_⟩
    simp only [ha, sq_abs]; exact hv.2
  have hle : v ⬝ᵥ (Q *ᵥ v) ≤ a ⬝ᵥ (Q *ᵥ a) := by
    rw [dot_quad, dot_quad]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hj : j ∈ V
    · by_cases hk : k ∈ V
      · have h1 : v j * v k ≤ a j * a k := by
          simp only [ha, ← abs_mul]; exact le_abs_self _
        have := mul_le_mul_of_nonneg_left h1 (hQ j hj k hk)
        nlinarith
      · simp [ha, hv.1 k hk]
    · simp [ha, hv.1 j hj]
  refine ⟨a, hamem, fun j => abs_nonneg _, fun z hz => ?_⟩
  exact quad_le_of_sph Q V _ (fun w hw => le_trans (hmax hw) hle) z hz

/-- A maximiser of the Rayleigh quotient of a symmetric form is an eigenvector on `V`. -/
lemma eigen_of_max (Q : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ j k, Q j k = Q k j)
    (V : Finset (Fin n)) (v : Fin n → ℝ) (hv : v ∈ sph V) (c : ℝ) (hc : v ⬝ᵥ (Q *ᵥ v) = c)
    (hmax : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2) :
    ∀ j ∈ V, (Q *ᵥ v) j = c * v j := by
  intro j hj
  set u : Fin n → ℝ := Pi.single j 1 with hu
  have humem := single_mem_sph hj
  have h1 : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) j := by simp [hu]
  have h2 : v ⬝ᵥ (Q *ᵥ u) = (Q *ᵥ v) j := by
    rw [dotProduct_mulVec]
    have : v ᵥ* Q = Q *ᵥ v := by
      funext k
      simp only [vecMul, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l k, mul_comm]
    rw [this]; simp [hu]
  have h3 : ∑ k, v k * u k = v j := by
    change v ⬝ᵥ u = v j
    simp [hu]
  set a := (Q *ᵥ v) j - c * v j with ha
  set b := u ⬝ᵥ (Q *ᵥ u) - c with hb
  have key : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := by
    intro t
    have hz : ∀ k, k ∉ V → (v + t • u) k = 0 := fun k hk => by
      have := humem.1 k hk
      simp [hv.1 k hk, hu, this]
    have := hmax _ hz
    have hL : (v + t • u) ⬝ᵥ (Q *ᵥ (v + t • u)) =
        c + 2 * t * (Q *ᵥ v) j + t ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, hc]
      ring
    have hR : ∑ k, (v + t • u) k ^ 2 = 1 + 2 * t * v j + t ^ 2 := by
      have : ∀ k, (v + t • u) k ^ 2 = v k ^ 2 + 2 * t * (v k * u k) + t ^ 2 * u k ^ 2 := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h3, hv.2, hu, humem.2, mul_one]
    rw [hL, hR] at this
    rw [ha, hb]; nlinarith
  have ha0 : a = 0 := by
    set d := |b| + 1 with hd
    have hdpos : 0 < d := by positivity
    have := key (a / d)
    have e : 2 * (a / d) * a + (a / d) ^ 2 * b = a ^ 2 * (2 * d + b) / d ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity), zero_mul] at this
    have h4 : 0 < 2 * d + b := by
      have := neg_abs_le b
      have := abs_nonneg b
      rw [hd]; linarith
    have h5 : a ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      exact absurd this (not_le.2 (mul_pos h h4))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

/-! ### The matrix `M` -/

open Classical in
/-- medium rows -/
noncomputable def med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsMedium A st i)

open Classical in
/-- large rows -/
noncomputable def lar (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsLarge A st i)

lemma mem_med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) :
    i ∈ med A st ↔ IsMedium A st i := by simp [med]

lemma p_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n) :
    0 ≤ p A st i j := sq_nonneg _

lemma w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    0 ≤ w A st i σ := by
  unfold w
  have : 0 ≤ st.r i ^ 4 := by positivity
  unfold K
  positivity

lemma eta_nonneg (k : ℕ) : 0 ≤ eta k := by unfold eta K; positivity

lemma eta_pos_of (V : Finset (Fin n)) (hV : V.Nonempty) : 0 < eta n := by
  obtain ⟨j, _⟩ := hV
  have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold eta K; positivity

lemma W_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    W A st j k = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i j * p A st i k) := by
  unfold W med
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma B_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    B A st j k = (1 / K) * ∑ i ∈ lar A st, if j = k then p A st i j else 0 := by
  unfold B lar
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply, smul_eq_mul]

lemma M_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = (W A st + B A st) j k + eta n * (oneV st j * oneV st k) := by
  unfold M
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma N_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    (W A st + B A st) j k = (W A st + B A st) k j := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma M_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = M A st k j := by
  rw [M_apply, M_apply, N_symm, mul_comm (oneV st j)]

lemma N_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    0 ≤ (W A st + B A st) j k := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  refine add_nonneg ?_ (mul_nonneg (by unfold K; norm_num) ?_)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (w_nonneg ..) (mul_nonneg (p_nonneg ..) (p_nonneg ..))
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    exacts [p_nonneg .., le_rfl]

lemma eta_le_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) {j k : Fin n} (hj : j ∈ st.V)
    (hk : k ∈ st.V) : eta n ≤ M A st j k := by
  rw [M_apply]
  have := N_nonneg A st j k
  simp only [oneV, if_pos hj, if_pos hk, mul_one]
  linarith

lemma dot_vecMulVec (a x : Fin n → ℝ) : x ⬝ᵥ (vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  have : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext j
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

lemma quad_W (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (W A st *ᵥ x) = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i ⬝ᵥ x) ^ 2 := by
  unfold W med
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dot_vecMulVec]

lemma quad_B (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (B A st *ᵥ x) = (1 / K) * ∑ i ∈ lar A st, ∑ j, p A st i j * x j ^ 2 := by
  unfold B lar
  simp only [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma quad_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ x) =
      x ⬝ᵥ ((W A st + B A st) *ᵥ x) + eta n * (oneV st ⬝ᵥ x) ^ 2 := by
  unfold M
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, dot_vecMulVec, smul_eq_mul]

lemma quad_W_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (W A st *ᵥ x) := by
  rw [quad_W]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
    mul_nonneg (w_nonneg ..) (sq_nonneg _)

lemma quad_B_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (B A st *ᵥ x) := by
  rw [quad_B]
  refine mul_nonneg (by unfold K; norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg ..) (sq_nonneg _)

lemma quad_M_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M A st *ᵥ x) := by
  rw [quad_M, add_mulVec, dotProduct_add]
  have := quad_W_nonneg A st x
  have := quad_B_nonneg A st x
  have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ x))
  linarith

/-! ### `L` as the largest Rayleigh value -/

/-- `L` is attained at a nonnegative unit vector and bounds the Rayleigh quotient. -/
theorem exists_L_max (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v ∈ sph st.V, (∀ j, 0 ≤ v j) ∧ v ⬝ᵥ (M A st *ᵥ v) = L A st ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  obtain ⟨v, hv, hv0, hmax⟩ := exists_max_nonneg (M A st) st.V hV
    (fun j hj k hk => le_trans (eta_nonneg n) (eta_le_M A st hj hk))
  have hL : L A st = v ⬝ᵥ (M A st *ᵥ v) := by
    unfold L
    rw [if_neg hV.ne_empty]
    refine IsGreatest.csSup_eq ⟨⟨v, hv.1, hv.2, rfl⟩, ?_⟩
    rintro ρ ⟨z, hz, hz1, rfl⟩
    have := hmax z hz
    rwa [hz1, mul_one] at this
  rw [hL]
  exact ⟨v, hv, hv0, rfl, hmax⟩

/-- Every vector supported on `V` has `zᵀMz ≤ L‖z‖²` (no nonemptiness needed). -/
theorem quad_le_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) : z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : z = 0 := funext fun j => hz j (by simp [h])
    simp [this]
  · obtain ⟨_, _, _, _, hmax⟩ := exists_L_max A st h
    exact hmax z hz

lemma L_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : 0 ≤ L A st := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · simp [L, h]
  · obtain ⟨v, _, _, hv, _⟩ := exists_L_max A st h
    rw [← hv]; exact quad_M_nonneg ..

/-- The top eigenvector of Lemma 4.3: strictly positive on `V`. -/
theorem exists_top (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
      (∀ j ∈ st.V, 0 < v j) ∧ (∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j) := by
  obtain ⟨v, hv, hv0, hval, hmax⟩ := exists_L_max A st hV
  have heig := eigen_of_max (M A st) (M_symm A st) st.V v hv (L A st) hval hmax
  have heta := eta_pos_of st.V hV
  have hex : ∃ k ∈ st.V, 0 < v k := by
    by_contra h
    push Not at h
    have : ∀ k, v k = 0 := fun k => by
      by_cases hk : k ∈ st.V
      · exact le_antisymm (h k hk) (hv0 k)
      · exact hv.1 k hk
    have h1 := hv.2
    simp [this] at h1
  obtain ⟨k0, hk0, hpos⟩ := hex
  refine ⟨v, hv.1, hv.2, fun j hj => ?_, heig⟩
  have h1 : 0 < (M A st *ᵥ v) j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · by_cases hk : k ∈ st.V
      · exact mul_nonneg (le_trans heta.le (eta_le_M A st hj hk)) (hv0 k)
      · simp [hv.1 k hk]
    · exact mul_pos (lt_of_lt_of_le heta (eta_le_M A st hj hk0)) hpos
  rw [heig j hj] at h1
  exact pos_of_mul_pos_right h1 (L_nonneg A st)

lemma dot_eig_supp (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v z : Fin n → ℝ) (c : ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) :
    z ⬝ᵥ (M A st *ᵥ v) = c * (z ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · rw [hv j hj]; ring
  · simp [hz j hj]

lemma dot_M_comm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ y) = y ⬝ᵥ (M A st *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  funext k
  simp only [vecMul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [M_symm A st l k, mul_comm]

/-- Any eigenvalue (on `V`) with an eigenvector strictly positive on `V` equals `L`. -/
theorem eq_L_of_pos_eigen (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (c : ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hpos : ∀ j ∈ st.V, 0 < v j)
    (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) : c = L A st := by
  obtain ⟨t, hts, _, htpos, hteig⟩ := exists_top A st hV
  have h1 := dot_eig_supp A st v t c hts hv
  have h2 := dot_eig_supp A st t v (L A st) hs hteig
  rw [dot_M_comm, h2, dotProduct_comm v t] at h1
  have h3 : 0 < t ⬝ᵥ v := by
    obtain ⟨j0, hj0⟩ := hV
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, mul_pos (htpos _ hj0) (hpos _ hj0)⟩
    by_cases hk : k ∈ st.V
    · exact (mul_pos (htpos _ hk) (hpos _ hk)).le
    · simp [hts k hk]
  exact (mul_right_cancel₀ h3.ne' h1).symm

/-- The spectral gap of Lemma 4.3, for any top eigenvector which is positive on `V`. -/
theorem gap (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (z : Fin n → ℝ) (hz : ∀ j, j ∉ st.V → z j = 0) (hzv : z ⬝ᵥ v = 0) :
    z ⬝ᵥ (M A st *ᵥ z) ≤ (L A st - eta n) * ∑ j, z j ^ 2 := by
  obtain ⟨v0, hv0, hv00, hmax⟩ := exists_max_nonneg (W A st + B A st) st.V hV
    (fun j _ k _ => N_nonneg A st j k)
  set lamN := v0 ⬝ᵥ ((W A st + B A st) *ᵥ v0) with hlam
  have hone : ∀ y : Fin n → ℝ, (∀ j, j ∉ st.V → y j = 0) → oneV st ⬝ᵥ y = ∑ j, y j := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ st.V
    · simp [oneV, hj]
    · simp [oneV, hj, hy j hj]
  have hsum1 : 1 ≤ (∑ j, v0 j) ^ 2 := by
    rw [← hv0.2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hv00 j
  have hLge : lamN + eta n ≤ L A st := by
    have h1 := quad_le_L A st v0 hv0.1
    rw [hv0.2, mul_one, quad_M, hone v0 hv0.1, ← hlam] at h1
    have := mul_le_mul_of_nonneg_left hsum1 (eta_nonneg n)
    linarith
  set a := ∑ j, z j with ha
  set b := -∑ j, v j with hb
  have hbne : b ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hV
    have : 0 < ∑ j, v j := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, hpos _ hj0⟩
      by_cases hk : k ∈ st.V
      · exact (hpos _ hk).le
      · simp [hs k hk]
    rw [hb]; exact neg_ne_zero.2 this.ne'
  set y := a • v + b • z with hy
  have hys : ∀ j, j ∉ st.V → y j = 0 := fun j hj => by simp [hy, hs j hj, hz j hj]
  have hysum : ∑ j, y j = 0 := by
    simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ha]
    rw [hb]; ring
  have h1 := hmax y hys
  have hyM : y ⬝ᵥ ((W A st + B A st) *ᵥ y) = y ⬝ᵥ (M A st *ᵥ y) := by
    rw [quad_M, hone y hys, hysum]; ring
  have hvv : v ⬝ᵥ (M A st *ᵥ v) = L A st := by
    rw [dot_eig_supp A st v v _ hs hv]
    have : v ⬝ᵥ v = 1 := by rw [← hv1]; simp only [dotProduct, sq]
    rw [this, mul_one]
  have hzMv : z ⬝ᵥ (M A st *ᵥ v) = 0 := by
    rw [dot_eig_supp A st v z _ hz hv, hzv, mul_zero]
  have hvMz : v ⬝ᵥ (M A st *ᵥ z) = 0 := by rw [dot_M_comm, hzMv]
  have hquad : y ⬝ᵥ (M A st *ᵥ y) = a ^ 2 * L A st + b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) := by
    simp only [hy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvv, hzMv, hvMz]
    ring
  have hnorm : ∑ j, y j ^ 2 = a ^ 2 + b ^ 2 * ∑ j, z j ^ 2 := by
    have : ∀ k, y k ^ 2 = a ^ 2 * v k ^ 2 + 2 * a * b * (z k * v k) + b ^ 2 * z k ^ 2 := by
      intro k; simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ k, z k * v k) = 0 from hzv, hv1]; ring
  rw [hyM, hquad, hnorm] at h1
  have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) ≤ b ^ 2 * (lamN * ∑ j, z j ^ 2) := by
    have : a ^ 2 * lamN ≤ a ^ 2 * L A st :=
      mul_le_mul_of_nonneg_left (by linarith [eta_nonneg n]) (sq_nonneg _)
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)

/-! ### Facts at a clean state -/

lemma p_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n)
    (hj : j ∉ st.T i) : p A st i j = 0 := by
  simp [p, b, hj]

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Classical

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Smooth

open Matrix VecBalPoly VecBalPoly.Dev.Static Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### `max(t,0)^3` is `C²` -/

lemma hasDerivAt_max_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (k + 2)) ((k + 2 : ℕ) * (max x 0) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (by omega)]
    rw [max_eq_right h.le, zero_pow (by omega : k + 1 ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, zero_pow (by omega : k + 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (by omega : k + 2 ≠ 0), sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ (k + 2)) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · exact Asymptotics.isLittleO_pow_id (by omega)
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq e

lemma deriv_max_pow (k : ℕ) :
    deriv (fun t : ℝ => (max t 0) ^ (k + 2)) = fun x => ((k + 2 : ℕ) : ℝ) * (max x 0) ^ (k + 1) :=
  funext fun x => (hasDerivAt_max_pow k x).deriv

lemma contDiff_one_max_sq : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 0 x).differentiableAt, ?_⟩
  rw [deriv_max_pow 0]
  fun_prop

/-- `t ↦ max(t,0)³` is `C²`. -/
theorem contDiff_max_cube : ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 1 x).differentiableAt, by simp, ?_⟩
  rw [deriv_max_pow 1]
  exact contDiff_const.mul contDiff_one_max_sq

/-! ### Smoothness of the entries of `M` -/

lemma contDiff_apply_n (j : Fin n) : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y j) :=
  contDiff_apply ℝ ℝ j

lemma contDiff_u (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => u A { st with x := y } i σ) := by
  have hd : ContDiff ℝ ∞ (fun y : Fin n → ℝ => st.c i + ∑ j ∈ st.T i, A i j * y j) :=
    contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply_n j))
  have hG : ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - y j ^ 2)) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.sub ((contDiff_apply_n j).pow 2))
  have := ((((contDiff_const (c := sgn σ)).mul hd).sub (contDiff_const (c := 2 * K ^ 3))).div_const
    (st.r i)).add (hG.div_const (2 * st.r i ^ 2))
  exact this.add (contDiff_const (c := 12 * K))

/-- Every entry of `M` is a smooth function of the coloring. -/
theorem contDiff_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => M A { st with x := y } j k) := by
  have e : (fun y : Fin n → ℝ => M A { st with x := y } j k) = fun y =>
      (∑ i ∈ med A st, ∑ σ : Bool,
        K ^ 2 / (2 * st.r i ^ 4) * Real.exp (u A { st with x := y } i σ / (2 * K))
          * (p A st i j * p A st i k))
      + B A st j k + eta n * (oneV st j * oneV st k) := by
    funext y
    rw [M_apply, Matrix.add_apply, W_apply]
    rfl
  rw [e]
  refine ((ContDiff.sum fun i _ => ContDiff.sum fun σ _ => ?_).add contDiff_const).add
    contDiff_const
  exact (contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_u A st i σ).div_const _))).mul contDiff_const

/-! ### The eigen-system and the inverse function theorem -/

/-- unknowns: coloring, vector, eigenvalue -/
abbrev E (n : ℕ) := (Fin n → ℝ) × ((Fin n → ℝ) × ℝ)

/-- the eigen-system `(y, v, l) ↦ (y, (M_V(y) v − l v ; v off V), ‖v‖²)` -/
noncomputable def sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : E n) : E n :=
  (z.1, fun j => if j ∈ st.V then
      (∑ k, M A { st with x := z.1 } j k * z.2.1 k) - z.2.2 * z.2.1 j else z.2.1 j,
    ∑ k, z.2.1 k ^ 2)

lemma contDiff_sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : ContDiff ℝ ∞ (sys A st) := by
  have hv : ∀ k : Fin n, ContDiff ℝ ∞ (fun z : E n => z.2.1 k) := fun k =>
    (contDiff_apply_n k).comp (contDiff_fst.comp contDiff_snd)
  refine contDiff_fst.prodMk (ContDiff.prodMk (contDiff_pi.2 fun j => ?_)
    (ContDiff.sum fun k _ => (hv k).pow 2))
  split_ifs
  · refine (ContDiff.sum fun k _ => ?_).sub ((contDiff_snd.comp contDiff_snd).mul (hv j))
    exact ((contDiff_M A st j k).comp contDiff_fst).mul (hv k)
  · exact hv j

lemma sys_fderiv_injective (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (δ : E n) (hδ : fderiv ℝ (sys A st) (st.x, v, L A st) δ = 0) : δ = 0 := by
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  -- first component
  have h1 : δ.1 = 0 := by
    have h := hsys.fst
    have h' : HasFDerivAt (fun z : E n => (sys A st z).1)
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) z0 := hasFDerivAt_fst
    have := congrArg (fun T : E n →L[ℝ] (Fin n → ℝ) => T δ) (h.unique h')
    simp only [ContinuousLinearMap.comp_apply, hδ, map_zero,
      ContinuousLinearMap.coe_fst'] at this
    exact this.symm
  obtain ⟨δy, dv, dl⟩ := δ
  simp only at h1
  subst h1
  -- derivative along the line
  have hline : HasDerivAt (fun t : ℝ => z0 + t • ((0 : Fin n → ℝ), dv, dl))
      ((0 : Fin n → ℝ), dv, dl) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : Fin n → ℝ), dv, dl) : E n)).const_add z0
  have hcomp : HasDerivAt (fun t : ℝ => sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))) 0 0 := by
    have h0 : z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n) = z0 := by simp
    have := (h0.symm ▸ hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0)
      (z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n))).comp_hasDerivAt (0 : ℝ) hline
    rw [hδ] at this
    exact this
  have hcomp2 := hcomp.hasFDerivAt.snd
  have hA : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1) 0 0 := by
    have := hcomp2.fst.hasDerivAt
    simpa using this
  have hN : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.2) 0 0 := by
    have := hcomp2.snd.hasDerivAt
    simpa using this
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hx : ∀ t : ℝ, st.x + t • (0 : Fin n → ℝ) = st.x := fun t => by simp
  -- norm equation
  have hnorm : ∑ k, v k * dv k = 0 := by
    have h' : HasDerivAt (fun t : ℝ => ∑ k, (v k + t * dv k) ^ 2)
        (∑ k, 2 * (v k * dv k)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (hlin (v k) (dv k)).fun_pow 2
      refine this.congr_deriv ?_
      simp; ring
    have := h'.unique hN
    rw [← Finset.mul_sum] at this
    linarith
  -- off `V`
  have hoff : ∀ j, j ∉ st.V → dv j = 0 := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => v j + t * dv j := by
      funext t
      simp [sys, hj, hz0]
    rw [e] at h
    exact (hlin (v j) (dv j)).unique h
  have hon : ∀ j ∈ st.V, (M A st *ᵥ dv) j - L A st * dv j = dl * v j := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => (∑ k, M A st j k * (v k + t * dv k))
            - (L A st + t * dl) * (v j + t * dv j) := by
      funext t
      simp only [sys, hz0, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hx,
        if_pos hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at h
    have h' : HasDerivAt (fun t : ℝ => (∑ k, M A st j k * (v k + t * dv k))
          - (L A st + t * dl) * (v j + t * dv j))
        ((∑ k, M A st j k * dv k) - (dl * v j + L A st * dv j)) 0 := by
      refine (HasDerivAt.fun_sum fun k _ => (hlin (v k) (dv k)).const_mul _).sub ?_
      exact ((hlin (L A st) dl).mul (hlin (v j) (dv j))).congr_deriv (by ring)
    have := h'.unique h
    rw [Pi.zero_apply] at this
    have e2 : (M A st *ᵥ dv) j = ∑ k, M A st j k * dv k := rfl
    rw [e2]; linarith
  have hdvv : dv ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]; exact hnorm
  have hdl : dl = 0 := by
    have h1 : v ⬝ᵥ (M A st *ᵥ dv) = 0 := by
      rw [dot_M_comm, dot_eig_supp A st v dv _ hoff hv, hdvv, mul_zero]
    have h2 : v ⬝ᵥ (M A st *ᵥ dv) = ∑ j, (L A st * (v j * dv j) + dl * v j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · have := hon j hj
        rw [show (M A st *ᵥ dv) j = L A st * dv j + dl * v j by linarith]; ring
      · simp [hs j hj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, hv1] at h2
    linarith
  have heig : ∀ j ∈ st.V, (M A st *ᵥ dv) j = L A st * dv j := fun j hj => by
    have := hon j hj
    rw [hdl, zero_mul] at this
    linarith
  have hg := gap A st hV v hs hv1 hpos hv dv hoff hdvv
  rw [dot_eig_supp A st dv dv _ hoff heig] at hg
  have hsq : dv ⬝ᵥ dv = ∑ j, dv j ^ 2 := by simp only [dotProduct, sq]
  rw [hsq] at hg
  have heta := eta_pos_of st.V hV
  have hZ : 0 ≤ ∑ j, dv j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : ∑ j, dv j ^ 2 = 0 := by
    have : eta n * ∑ j, dv j ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this heta) hZ
  have hdv : dv = 0 := by
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (dv k))).1 hZ0 j
      (Finset.mem_univ j)
    simpa using this
  rw [hdv, hdl]; rfl

/-- `L` is smooth in the coloring at the state's own coloring (nonempty active set). -/
theorem contDiffAt_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) st.x := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  have hlam : ContDiffAt ℝ ∞ (fun y => (g (ι y)).2.2) st.x := hcomp.snd.snd
  refine hlam.congr_of_eventuallyEq ?_
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  exact (eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig).symm

/-- `L` is a smooth function of the coloring, for every state (`V, Tᵢ, cᵢ, rᵢ` fixed). -/
theorem contDiff_L_all (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : (fun y : Fin n → ℝ => L A { st with x := y }) = fun _ => 0 := by
      funext y; simp [L, h]
    rw [this]; exact contDiff_const
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact contDiffAt_L A { st with x := y } h

/-- `Φ(y) = max(L(y) − 1, 0)³ − η‖y‖²` is `C²` (every state). -/
theorem contDiff_phiAt (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ 2 (phiAt A st) := by
  have hL : ContDiff ℝ 2 (fun y : Fin n → ℝ => L A { st with x := y }) :=
    (contDiff_L_all A st).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := contDiff_max_cube.comp (hL.sub (contDiff_const (c := (1 : ℝ))))
  have h2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => eta n * ∑ j, y j ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  exact h1.sub h2

end VecBalPoly.Dev.Smooth
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.P45

open Matrix VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth Filter Topology Asymptotics

variable {m n : ℕ}

/-! ### One-variable calculus -/

lemma taylor2 (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      |g t - (g 0 + deriv g 0 * t + deriv (deriv g) 0 / 2 * t ^ 2)| ≤ ε * t ^ 2 := by
  have h := (taylor_isLittleO_univ (f := g) (x₀ := 0) (n := 2) hg).def hε
  filter_upwards [h] with t ht
  have e : taylorWithinEval g 2 Set.univ 0 t
      = g 0 + deriv g 0 * t + deriv (deriv g) 0 / 2 * t ^ 2 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDerivWithin_univ,
      iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul, Nat.factorial]
    push_cast
    ring
  rw [e] at ht
  simpa [Real.norm_eq_abs, abs_pow, sq_abs] using ht

lemma second_le (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (bnd C : ℝ)
    (hu : ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ), f t ≤ f 0 + t ^ 2 / 2 * (bnd + ε))
    (hl : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 - C * t ^ 2 ≤ f t) :
    deriv f 0 = 0 ∧ deriv (deriv f) 0 ≤ bnd := by
  set a := deriv f 0 with ha
  set b := deriv (deriv f) 0 with hb
  have ha0 : a = 0 := by
    set K0 := |C| + |bnd| + |b| + 2 with hK0
    have key : ∀ᶠ t in 𝓝 (0 : ℝ), |a * t| ≤ K0 * t ^ 2 := by
      filter_upwards [hu 1 one_pos, hl, taylor2 f hf 1 one_pos] with t h1 h2 h3
      rw [← ha, ← hb, abs_le] at h3
      have ht := sq_nonneg t
      have c1 := mul_le_mul_of_nonneg_right (le_abs_self C) ht
      have c2 := mul_le_mul_of_nonneg_right (le_abs_self bnd) ht
      have c3 := mul_le_mul_of_nonneg_right (le_abs_self b) ht
      have c4 := mul_le_mul_of_nonneg_right (neg_le_abs b) ht
      have n1 := mul_nonneg (abs_nonneg C) ht
      have n2 := mul_nonneg (abs_nonneg bnd) ht
      have n3 := mul_nonneg (abs_nonneg b) ht
      rw [abs_le, hK0]
      constructor <;> nlinarith [h3.1, h3.2]
    have key2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |a| ≤ K0 * |t| := by
      filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
      have htp : 0 < |t| := abs_pos.2 ht
      rw [abs_mul, ← sq_abs t, sq, ← mul_assoc] at h
      exact le_of_mul_le_mul_right h htp
    have lim : Tendsto (fun t : ℝ => K0 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => K0 * |t| := by fun_prop
      have := this.tendsto 0
      simp only [abs_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto lim key2
    exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  refine ⟨ha0, ?_⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b ≤ bnd + ε := by
    have hε3 : (0 : ℝ) < ε / 4 := by positivity
    filter_upwards [(hu (ε / 4) hε3).filter_mono nhdsWithin_le_nhds,
      (taylor2 f hf (ε / 4) hε3).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with t h1 h2 ht
    rw [← ha, ← hb, ha0, abs_le] at h2
    have htp : 0 < t ^ 2 := by
      have : t ≠ 0 := ht
      positivity
    have : t ^ 2 * b ≤ t ^ 2 * (bnd + ε) := by
      have := mul_pos htp hε
      nlinarith [h2.1]
    exact le_of_mul_le_mul_left this htp
  obtain ⟨t, ht⟩ := h3.exists
  exact ht

/-! ### Elementary vector facts -/

lemma dot_sq_le (a z : Fin n → ℝ) : (a ⬝ᵥ z) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, z j ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma dot_self_sq (a : Fin n → ℝ) : a ⬝ᵥ a = ∑ j, a j ^ 2 := by
  simp only [dotProduct, sq]

/-! ### The perturbation estimate -/

lemma amgm (X Q Z δ t : ℝ) (hQ0 : 0 ≤ Q) (hZ0 : 0 ≤ Z) (h1δ : 0 < 1 - δ)
    (hX2 : X ^ 2 ≤ Z * Q) : 2 * |t| * X ≤ (1 - δ) * Q + t ^ 2 * Z / (1 - δ) := by
  have hA0 : 0 ≤ (1 - δ) * Q := mul_nonneg h1δ.le hQ0
  have hB0 : 0 ≤ t ^ 2 * Z / (1 - δ) := div_nonneg (mul_nonneg (sq_nonneg _) hZ0) h1δ.le
  have hAB : (1 - δ) * Q * (t ^ 2 * Z / (1 - δ)) = t ^ 2 * (Z * Q) := by
    field_simp
  refine le_of_sq_le_sq ?_ (add_nonneg hA0 hB0)
  have e : (2 * |t| * X) ^ 2 = 4 * (t ^ 2 * X ^ 2) := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  have h1 := mul_le_mul_of_nonneg_left hX2 (sq_nonneg t)
  nlinarith only [e, h1, hAB, sq_nonneg ((1 - δ) * Q - t ^ 2 * Z / (1 - δ))]

set_option maxHeartbeats 400000 in
theorem perturb {κ : Type*} (I : Finset κ) (V : Finset (Fin n))
    (Mm : Matrix (Fin n) (Fin n) ℝ) (L0 gp : ℝ) (v y : Fin n → ℝ)
    (P : κ → Fin n → ℝ) (c : κ → ℝ → ℝ) (c1 c2 : κ → ℝ) (f : ℝ → ℝ)
    (hL0 : 0 < L0) (hgp : 0 < gp)
    (hv : v ∈ sph V) (hvM : v ⬝ᵥ (Mm *ᵥ v) = L0)
    (hcross : ∀ w : Fin n → ℝ, (∀ j, j ∉ V → w j = 0) → w ⬝ᵥ v = 0 → ∀ α : ℝ,
      (α • v + w) ⬝ᵥ (Mm *ᵥ (α • v + w)) = α ^ 2 * L0 + w ⬝ᵥ (Mm *ᵥ w))
    (hgap : ∀ w : Fin n → ℝ, (∀ j, j ∉ V → w j = 0) → w ⬝ᵥ v = 0 →
      gp * ∑ j, w j ^ 2 ≤ L0 * ∑ j, w j ^ 2 - w ⬝ᵥ (Mm *ᵥ w))
    (hspec : ∀ w : Fin n → ℝ, (∀ j, j ∉ V → w j = 0) →
      (w ⬝ᵥ y) ^ 2 ≤ 2 / L0 * (∑ j, y j ^ 2) * (L0 * ∑ j, w j ^ 2 - w ⬝ᵥ (Mm *ᵥ w)))
    (hy : ∀ w : Fin n → ℝ, w ⬝ᵥ y = ∑ k ∈ I, c1 k * (P k ⬝ᵥ v) * (P k ⬝ᵥ w))
    (hyv : v ⬝ᵥ y = 0)
    (hc : ∀ k, Continuous (c k))
    (hρ : ∀ k, ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |c k t - c k 0 - (c1 k * t + c2 k / 2 * t ^ 2)| ≤ ε * t ^ 2)
    (hatt : ∀ t, ∃ z ∈ sph V,
      f t = z ⬝ᵥ (Mm *ᵥ z) + ∑ k ∈ I, (c k t - c k 0) * (P k ⬝ᵥ z) ^ 2)
    (hub : ∀ t, ∀ z ∈ sph V,
      z ⬝ᵥ (Mm *ᵥ z) + ∑ k ∈ I, (c k t - c k 0) * (P k ⬝ᵥ z) ^ 2 ≤ f t)
    (hf0 : f 0 = L0) (hf : ContDiff ℝ 2 f) :
    deriv f 0 = 0 ∧
      deriv (deriv f) 0 ≤ (∑ k ∈ I, c2 k * (P k ⬝ᵥ v) ^ 2) + 4 / L0 * ∑ j, y j ^ 2 := by
  set N : κ → ℝ := fun k => ∑ j, P k j ^ 2 with hN
  have hN0 : ∀ k, 0 ≤ N k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set α : κ → ℝ := fun k => P k ⬝ᵥ v with hα
  set Y := ∑ j, y j ^ 2 with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hπN : ∀ k, ∀ z ∈ sph V, (P k ⬝ᵥ z) ^ 2 ≤ N k := by
    intro k z hz
    have := dot_sq_le (P k) z
    rwa [hz.2, mul_one] at this
  have hαN : ∀ k, α k ^ 2 ≤ N k := fun k => hπN k v hv
  have hc1v : ∑ k ∈ I, c1 k * α k ^ 2 = 0 := by
    rw [← hyv, hy v]
    exact Finset.sum_congr rfl fun k _ => by simp only [hα]; ring
  have hρsum : ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      ∑ k ∈ I, |c k t - c k 0 - (c1 k * t + c2 k / 2 * t ^ 2)| * N k ≤ ε * t ^ 2 := by
    intro ε hε
    set S := ∑ k ∈ I, N k with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hN0 k
    have hε' : 0 < ε / (S + 1) := by positivity
    have : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k ∈ I,
        |c k t - c k 0 - (c1 k * t + c2 k / 2 * t ^ 2)| ≤ ε / (S + 1) * t ^ 2 :=
      (eventually_all_finset I).2 fun k _ => hρ k _ hε'
    filter_upwards [this] with t ht
    calc _ ≤ ∑ k ∈ I, ε / (S + 1) * t ^ 2 * N k :=
          Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (ht k hk) (hN0 k)
      _ = ε / (S + 1) * t ^ 2 * S := by rw [← Finset.mul_sum]
      _ ≤ ε / (S + 1) * t ^ 2 * (S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε * t ^ 2 := by field_simp
  have hsplit : ∀ (t : ℝ) (z : Fin n → ℝ),
      ∑ k ∈ I, (c k t - c k 0) * (P k ⬝ᵥ z) ^ 2 =
        t * (∑ k ∈ I, c1 k * (P k ⬝ᵥ z) ^ 2) + t ^ 2 / 2 * (∑ k ∈ I, c2 k * (P k ⬝ᵥ z) ^ 2)
        + ∑ k ∈ I, (c k t - c k 0 - (c1 k * t + c2 k / 2 * t ^ 2)) * (P k ⬝ᵥ z) ^ 2 := by
    intro t z
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hρabs : ∀ (t : ℝ), ∀ z ∈ sph V,
      |∑ k ∈ I, (c k t - c k 0 - (c1 k * t + c2 k / 2 * t ^ 2)) * (P k ⬝ᵥ z) ^ 2| ≤
        ∑ k ∈ I, |c k t - c k 0 - (c1 k * t + c2 k / 2 * t ^ 2)| * N k := by
    intro t z hz
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (P k ⬝ᵥ z))]
    exact mul_le_mul_of_nonneg_left (hπN k z hz) (abs_nonneg _)
  -- lower bound
  set S2 := ∑ k ∈ I, c2 k * α k ^ 2 with hS2
  have hlow : ∀ᶠ t in 𝓝 (0 : ℝ), f 0 - (|S2| + 1) * t ^ 2 ≤ f t := by
    filter_upwards [hρsum 1 one_pos] with t ht
    have h1 := hub t v hv
    rw [hvM, hsplit t v] at h1
    simp only [show ∀ k, P k ⬝ᵥ v = α k from fun _ => rfl] at h1
    rw [hc1v, ← hS2] at h1
    have h2 := (abs_le.1 (le_trans (hρabs t v hv) ht)).1
    simp only [show ∀ k, P k ⬝ᵥ v = α k from fun _ => rfl] at h2
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le S2) (sq_nonneg t)
    have h4 := mul_nonneg (sq_nonneg t) (abs_nonneg S2)
    rw [hf0]; nlinarith
  refine second_le f hf _ (|S2| + 1) (fun ε hε => ?_) hlow
  have hε4 : 0 < ε / 4 := by positivity
  -- closeness of second order coefficient
  set C1 := ∑ k ∈ I, |c1 k| * N k with hC1
  have hC10 : 0 ≤ C1 := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hN0 k)
  set E : ℝ → ℝ := fun r => ∑ k ∈ I, |c2 k| *
    (r * α k ^ 2 + 2 * |α k| * Real.sqrt (N k * r) + N k * r) with hE
  have hEc : Continuous E := by
    simp only [hE]
    fun_prop
  have hE0 : E 0 = 0 := by simp [hE]
  have hEev : ∀ᶠ r in 𝓝 (0 : ℝ), E r < ε / 4 := by
    have := hEc.tendsto 0
    rw [hE0] at this
    exact this.eventually_lt_const hε4
  obtain ⟨τ, hτ, hτE⟩ := Metric.eventually_nhds_iff.1 hEev
  -- smallness of the orthogonal part
  set Dl : ℝ → ℝ := fun t => ∑ k ∈ I, |c k t - c k 0| * (2 * N k) with hDl
  have hDc : Continuous Dl := by
    simp only [hDl]
    exact continuous_finsetSum _ fun k _ =>
      (((hc k).sub continuous_const).abs).mul continuous_const
  have hD0 : Dl 0 = 0 := by simp [hDl]
  have hDev : ∀ᶠ t in 𝓝 (0 : ℝ), Dl t < gp * (τ / 2) := by
    have := hDc.tendsto 0
    rw [hD0] at this
    exact this.eventually_lt_const (by positivity)
  have hδev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C1 / gp < 1 / 2 := by
    have : Continuous fun t : ℝ => |t| * C1 / gp := by fun_prop
    have := this.tendsto 0
    simp only [abs_zero, zero_mul, zero_div] at this
    exact this.eventually_lt_const (by norm_num)
  have hfracev : ∀ᶠ t in 𝓝 (0 : ℝ),
      4 / L0 * Y / (1 - |t| * C1 / gp) < 4 / L0 * Y + ε / 4 := by
    have : ContinuousAt (fun t : ℝ => 4 / L0 * Y / (1 - |t| * C1 / gp)) 0 := by
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp
    have h := this.tendsto
    simp only [abs_zero, zero_mul, zero_div, sub_zero, div_one] at h
    exact h.eventually_lt_const (by linarith)
  filter_upwards [hρsum (ε / 8) (by positivity), hDev, hδev, hfracev] with t hr hD hδ hfrac
  obtain ⟨z, hz, hzf⟩ := hatt t
  set a := z ⬝ᵥ v with ha
  set w := z - a • v with hw
  have hzw : z = a • v + w := by rw [hw]; abel
  have hws : ∀ j, j ∉ V → w j = 0 := fun j hj => by
    simp [hw, hz.1 j hj, hv.1 j hj]
  have hvv : v ⬝ᵥ v = 1 := by rw [dot_self_sq, hv.2]
  have hwv : w ⬝ᵥ v = 0 := by
    rw [hw, sub_dotProduct, smul_dotProduct, hvv, ← ha, smul_eq_mul, mul_one, sub_self]
  set r := ∑ j, w j ^ 2 with hrr
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hwr : r = ∑ j, w j ^ 2 := hrr
  have har : a ^ 2 + r = 1 := by
    have h1 : z ⬝ᵥ z = 1 := by rw [dot_self_sq, hz.2]
    have h2 : w ⬝ᵥ w = r := (dot_self_sq w).trans hwr.symm
    have hvw : v ⬝ᵥ w = 0 := by rw [dotProduct_comm, hwv]
    rw [hzw] at h1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hvv, hwv, hvw, h2] at h1
    linear_combination h1
  have ha1 : |a| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  set Q := L0 * r - w ⬝ᵥ (Mm *ᵥ w) with hQ
  have hQgap : gp * r ≤ Q := by rw [hQ, hwr]; exact hgap w hws hwv
  have hQ0 : 0 ≤ Q := le_trans (mul_nonneg hgp.le hr0) hQgap
  have hzM : z ⬝ᵥ (Mm *ᵥ z) = L0 - Q := by
    have e : a ^ 2 = 1 - r := by linarith
    conv_lhs => rw [hzw]
    rw [hcross w hws hwv a, hQ, e]; ring
  have hQspec : (w ⬝ᵥ y) ^ 2 ≤ 2 / L0 * Y * Q := by rw [hQ, hwr]; exact hspec w hws
  have hωN' : ∀ k, (P k ⬝ᵥ w) ^ 2 ≤ N k * r := fun k => by rw [hwr]; exact dot_sq_le (P k) w
  clear_value r Q a
  have hrτ : r < τ := by
    have h1 := hub t v hv
    rw [hvM, ← hzf.symm.trans rfl] at h1
    have h2 : Q ≤ Dl t := by
      have h3 : ∑ k ∈ I, (c k t - c k 0) * (P k ⬝ᵥ z) ^ 2
          - ∑ k ∈ I, (c k t - c k 0) * (P k ⬝ᵥ v) ^ 2 ≤ Dl t := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← mul_sub]
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have p1 := hπN k z hz
        have p2 := hπN k v hv
        have p3 := sq_nonneg (P k ⬝ᵥ z)
        have p4 := sq_nonneg (P k ⬝ᵥ v)
        rw [abs_le]; constructor <;> linarith
      have h4 := hub t v hv
      rw [hvM, hzf, hzM] at h4
      linarith
    have : gp * r < gp * (τ / 2) := lt_of_le_of_lt (hQgap.trans h2) hD
    have := lt_of_mul_lt_mul_left this hgp.le
    linarith
  have hErr : E r < ε / 4 := by
    refine hτE ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    exact hrτ
  set ω : κ → ℝ := fun k => P k ⬝ᵥ w with hω
  have hπ : ∀ k, P k ⬝ᵥ z = a * α k + ω k := fun k => by
    conv_lhs => rw [hzw]
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hωN : ∀ k, ω k ^ 2 ≤ N k * r := hωN'
  have hsecond : ∑ k ∈ I, c2 k * (P k ⬝ᵥ z) ^ 2 ≤ S2 + E r := by
    have : ∑ k ∈ I, c2 k * (P k ⬝ᵥ z) ^ 2 - S2 ≤ E r := by
      rw [hS2, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_sub]
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have e : (P k ⬝ᵥ z) ^ 2 - α k ^ 2 =
          -(r * α k ^ 2) + 2 * (a * (α k * ω k)) + ω k ^ 2 := by
        have : a ^ 2 = 1 - r := by linarith
        rw [hπ]
        linear_combination (α k ^ 2) * this
      have h1 : |a * (α k * ω k)| ≤ |α k| * Real.sqrt (N k * r) := by
        rw [abs_mul, abs_mul]
        refine le_trans (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha1) ?_
        exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (hωN k)) (abs_nonneg _)
      have h2 := abs_le.1 h1
      have h3 := mul_nonneg hr0 (sq_nonneg (α k))
      have h4 := sq_nonneg (ω k)
      have h5 := hωN k
      rw [e, abs_le]
      constructor <;> nlinarith [h2.1, h2.2]
    linarith
  set δ := |t| * C1 / gp with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have h1δ : 0 < 1 - δ := by linarith
  have hfirst : t * (∑ k ∈ I, c1 k * (P k ⬝ᵥ z) ^ 2) ≤
      Q + t ^ 2 * (2 / L0 * Y) / (1 - δ) := by
    have e : ∑ k ∈ I, c1 k * (P k ⬝ᵥ z) ^ 2 =
        2 * a * (w ⬝ᵥ y) + ∑ k ∈ I, c1 k * ω k ^ 2 := by
      have : ∑ k ∈ I, c1 k * (P k ⬝ᵥ z) ^ 2 =
          a ^ 2 * (∑ k ∈ I, c1 k * α k ^ 2) + 2 * a * (∑ k ∈ I, c1 k * α k * ω k)
            + ∑ k ∈ I, c1 k * ω k ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [hπ]; ring
      rw [this, hc1v, hy w]; simp only [hα, hω]; ring
    have h3 : |∑ k ∈ I, c1 k * ω k ^ 2| ≤ C1 * r := by
      rw [hC1, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (ω k)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hωN k) (abs_nonneg _)
    have h4 : |t * ∑ k ∈ I, c1 k * ω k ^ 2| ≤ δ * Q := by
      rw [abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) ?_
      have : |t| * (C1 * r) = δ * (gp * r) := by
        rw [hδd]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hQgap hδ0
    set X := |w ⬝ᵥ y| with hX
    have hX2 : X ^ 2 ≤ 2 / L0 * Y * Q := by
      rw [hX, sq_abs]; exact hQspec
    set Z := 2 / L0 * Y with hZ
    have hZ0 : 0 ≤ Z := by positivity
    have h5 : 2 * |t| * X ≤ (1 - δ) * Q + t ^ 2 * Z / (1 - δ) :=
      amgm X Q Z δ t hQ0 hZ0 h1δ hX2
    have h7 : t * (2 * a * (w ⬝ᵥ y)) ≤ 2 * |t| * X := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two, ← hX]
      have := mul_le_of_le_one_left (abs_nonneg (w ⬝ᵥ y)) ha1
      rw [← hX] at this
      have := mul_le_mul_of_nonneg_left this (mul_nonneg (zero_le_two (α := ℝ)) (abs_nonneg t))
      linarith
    have h8 := (le_abs_self _).trans h4
    rw [e, mul_add]
    linarith
  have hrem := (abs_le.1 (le_trans (hρabs t z hz) hr)).2
  rw [hzf, hzM, hsplit t z, hf0]
  have h9 := mul_le_mul_of_nonneg_left (hsecond.trans (add_le_add_right hErr.le S2))
    (div_nonneg (sq_nonneg t) zero_le_two)
  have h10 : t ^ 2 * (2 / L0 * Y) / (1 - δ) = t ^ 2 / 2 * (4 / L0 * Y / (1 - δ)) := by
    ring
  have h11 := mul_le_mul_of_nonneg_left hfrac.le
    (div_nonneg (sq_nonneg t) (zero_le_two (α := ℝ)))
  rw [h10] at hfirst
  have h12 := mul_nonneg (sq_nonneg t) hε.le
  linarith

/-! ### The spectral cross-term bound -/

lemma sum_coe_supp (V : Finset (Fin n)) (f : Fin n → ℝ) (hf : ∀ j, j ∉ V → f j = 0) :
    ∑ j : V, f j.1 = ∑ j, f j := by
  rw [Finset.sum_coe_sort V f]
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j hj

lemma dot_res (V : Finset (Fin n)) (a b : Fin n → ℝ) (hb : ∀ j, j ∉ V → b j = 0) :
    (fun j : V => a j.1) ⬝ᵥ (fun j : V => b j.1) = a ⬝ᵥ b :=
  sum_coe_supp V (fun j => a j * b j) (fun j hj => by simp [hb j hj])

lemma MV_res (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) :
    MV A st *ᵥ (fun j : st.V => z j.1) = fun j : st.V => (M A st *ᵥ z) j.1 := by
  funext j
  exact sum_coe_supp st.V (fun k => M A st j.1 k * z k) (fun k hk => by simp [hz k hk])

lemma spec_bound (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (L0 : ℝ) (hL0 : 0 < L0)
    (hLq : ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
      z ⬝ᵥ (M A st *ᵥ z) ≤ L0 * ∑ j, z j ^ 2)
    (w y : Fin n → ℝ) (hw : ∀ j, j ∉ st.V → w j = 0) (hy : ∀ j, j ∉ st.V → y j = 0)
    (horth : ∀ (b : st.V → ℝ) (μ : ℝ), L0 / 2 ≤ μ → MV A st *ᵥ b = μ • b →
      b ⬝ᵥ (fun j : st.V => y j.1) = 0) :
    (w ⬝ᵥ y) ^ 2 ≤ 2 / L0 * (∑ j, y j ^ 2) * (L0 * ∑ j, w j ^ 2 - w ⬝ᵥ (M A st *ᵥ w)) := by
  have hH : (MV A st).IsHermitian := by
    refine Matrix.IsHermitian.ext fun j k => ?_
    simp only [star_trivial, MV, submatrix_apply]
    exact M_symm ..
  have hT' : (MV A st)ᵀ = MV A st := by
    ext a c
    exact M_symm ..
  set ev := hH.eigenvalues with hev
  set bas := hH.eigenvectorBasis with hbas
  set wr : st.V → ℝ := fun j => w j.1 with hwr
  set yr : st.V → ℝ := fun j => y j.1 with hyr
  set a : st.V → ℝ := fun k => (bas k).ofLp ⬝ᵥ wr with ha
  set β : st.V → ℝ := fun k => (bas k).ofLp ⬝ᵥ yr with hβ
  have hbk : ∀ k, MV A st *ᵥ (bas k).ofLp = ev k • (bas k).ofLp :=
    fun k => hH.mulVec_eigenvectorBasis k
  have parseval : ∀ x z : st.V → ℝ,
      x ⬝ᵥ z = ∑ k, ((bas k).ofLp ⬝ᵥ x) * ((bas k).ofLp ⬝ᵥ z) := by
    intro x z
    have := bas.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 z)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [dotProduct_comm x z, ← this]
    exact Finset.sum_congr rfl fun k _ => by
      rw [dotProduct_comm z]
  have hMw : ∀ k, (bas k).ofLp ⬝ᵥ (MV A st *ᵥ wr) = ev k * a k := by
    intro k
    rw [dotProduct_mulVec, ← mulVec_transpose, hT', hbk, smul_dotProduct, smul_eq_mul]
  have hwsq : ∑ j, w j ^ 2 = ∑ k, a k ^ 2 := by
    rw [← dot_self_sq, ← dot_res st.V w w hw, parseval]
    exact Finset.sum_congr rfl fun k _ => by rw [sq]
  have hysq : ∑ j, y j ^ 2 = ∑ k, β k ^ 2 := by
    rw [← dot_self_sq, ← dot_res st.V y y hy, parseval]
    exact Finset.sum_congr rfl fun k _ => by rw [sq]
  have hwy : w ⬝ᵥ y = ∑ k, a k * β k := by
    rw [← dot_res st.V w y hy, parseval]
  have hwMw : w ⬝ᵥ (M A st *ᵥ w) = ∑ k, ev k * a k ^ 2 := by
    have e : wr ⬝ᵥ (MV A st *ᵥ wr) = w ⬝ᵥ (M A st *ᵥ w) := by
      rw [hwr, MV_res A st w hw]
      exact sum_coe_supp st.V (fun j => w j * (M A st *ᵥ w) j) (fun j hj => by simp [hw j hj])
    rw [← e, parseval]
    exact Finset.sum_congr rfl fun k _ => by rw [hMw]; simp only [ha]; ring
  have hevle : ∀ k, ev k ≤ L0 := by
    intro k
    set z : Fin n → ℝ := fun j => if h : j ∈ st.V then (bas k).ofLp ⟨j, h⟩ else 0 with hz
    have hz0 : ∀ j, j ∉ st.V → z j = 0 := fun j hj => by simp [hz, hj]
    have hzb : (fun j : st.V => z j.1) = (bas k).ofLp := by
      funext j; simp [hz, j.2]
    have hnorm : (bas k).ofLp ⬝ᵥ (bas k).ofLp = 1 := by
      have h1 : inner ℝ (bas k) (bas k) = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, bas.orthonormal.1 k, one_pow]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
    have h1 : ∑ j, z j ^ 2 = 1 := by
      rw [← dot_self_sq, ← dot_res st.V z z hz0, hzb, hnorm]
    have h2 : z ⬝ᵥ (M A st *ᵥ z) = ev k := by
      have e : (fun j : st.V => z j.1) ⬝ᵥ (MV A st *ᵥ (fun j : st.V => z j.1))
          = z ⬝ᵥ (M A st *ᵥ z) := by
        rw [MV_res A st z hz0]
        exact sum_coe_supp st.V (fun j => z j * (M A st *ᵥ z) j) (fun j hj => by simp [hz0 j hj])
      rw [← e, hzb, hbk, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
    have := hLq z hz0
    rwa [h1, h2, mul_one] at this
  set J := Finset.univ.filter (fun k => ¬ L0 / 2 ≤ ev k) with hJ
  have hβ0 : ∀ k, k ∉ J → β k = 0 := by
    intro k hk
    have : L0 / 2 ≤ ev k := by
      by_contra h
      exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    exact horth _ _ this (hbk k)
  have hwy' : w ⬝ᵥ y = ∑ k ∈ J, a k * β k := by
    rw [hwy]
    exact (Finset.sum_subset (Finset.subset_univ J) fun k _ hk => by rw [hβ0 k hk, mul_zero]).symm
  have hQ : L0 * ∑ j, w j ^ 2 - w ⬝ᵥ (M A st *ᵥ w) = ∑ k, (L0 - ev k) * a k ^ 2 := by
    rw [hwsq, hwMw, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hJa : L0 / 2 * ∑ k ∈ J, a k ^ 2 ≤ ∑ k, (L0 - ev k) * a k ^ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        fun k _ _ => mul_nonneg (sub_nonneg.2 (hevle k)) (sq_nonneg _))
    have : ¬ L0 / 2 ≤ ev k := (Finset.mem_filter.1 hk).2
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hJβ : ∑ k ∈ J, β k ^ 2 ≤ ∑ j, y j ^ 2 := by
    rw [hysq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ => sq_nonneg _
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq J a β
  rw [← hwy'] at hCS
  rw [hQ]
  set Y := ∑ j, y j ^ 2 with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set R := ∑ k, (L0 - ev k) * a k ^ 2 with hR
  have hSa : ∑ k ∈ J, a k ^ 2 ≤ 2 / L0 * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
    linarith
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => mul_nonneg (sub_nonneg.2 (hevle k)) (sq_nonneg _)
  calc (w ⬝ᵥ y) ^ 2 ≤ (∑ k ∈ J, a k ^ 2) * ∑ k ∈ J, β k ^ 2 := hCS
    _ ≤ (2 / L0 * R) * Y :=
        mul_le_mul hSa hJβ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (div_nonneg zero_le_two hL0.le) hR0)
    _ = 2 / L0 * Y * R := by ring

/-! ### The weights along a line -/

/-- first-order coefficient of `u` along `h` -/
noncomputable def u1 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ)
    (i : Fin m) (σ : Bool) : ℝ :=
  gradU A st i σ ⬝ᵥ h

/-- second derivative of `u` along `h` -/
noncomputable def u2 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ)
    (i : Fin m) : ℝ :=
  -((∑ j, p A st i j * h j ^ 2) / st.r i ^ 2)

lemma u_line (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hT : ∀ i, st.T i ⊆ st.V)
    (h : Fin n → ℝ) (i : Fin m) (σ : Bool) (t : ℝ) :
    u A { st with x := st.x + t • h } i σ =
      u A st i σ + u1 A st h i σ * t + u2 A st h i / 2 * t ^ 2 := by
  have hsumT : ∀ f : Fin n → ℝ, (∀ j, j ∉ st.T i → f j = 0) → ∑ j, f j = ∑ j ∈ st.T i, f j :=
    fun f hf => (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => hf j hj).symm
  have h1 : u1 A st h i σ = sgn σ * (∑ j ∈ st.T i, A i j * h j) / st.r i
      - (∑ j ∈ st.T i, A i j ^ 2 * st.x j * h j) / st.r i ^ 2 := by
    unfold u1 dotProduct
    rw [hsumT (fun j => gradU A st i σ j * h j) (fun j hj => by
      simp [gradU, p, VecBalPoly.b, hj])]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [gradU, p, VecBalPoly.b, if_pos (hT i hj), if_pos hj]
    ring
  have h2 : u2 A st h i = -((∑ j ∈ st.T i, A i j ^ 2 * h j ^ 2) / st.r i ^ 2) := by
    unfold u2
    rw [hsumT (fun j => p A st i j * h j ^ 2) (fun j hj => by simp [p, VecBalPoly.b, hj])]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by simp only [p, VecBalPoly.b, if_pos hj]
  have hd : VecBalPoly.d A { st with x := st.x + t • h } i =
      VecBalPoly.d A st i + t * ∑ j ∈ st.T i, A i j * h j := by
    simp only [VecBalPoly.d]
    rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hG : VecBalPoly.G A { st with x := st.x + t • h } i =
      VecBalPoly.G A st i - 2 * t * (∑ j ∈ st.T i, A i j ^ 2 * st.x j * h j)
        - t ^ 2 * ∑ j ∈ st.T i, A i j ^ 2 * h j ^ 2 := by
    simp only [VecBalPoly.G]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, h2]
  unfold u
  rw [hd, hG]
  ring

/-- the weight along the line -/
noncomputable def cw (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ)
    (k : Fin m × Bool) (t : ℝ) : ℝ :=
  w A { st with x := st.x + t • h } k.1 k.2

lemma cw_zero (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ) (k : Fin m × Bool) :
    cw A st h k 0 = w A st k.1 k.2 := by
  unfold cw
  rw [zero_smul, add_zero]

lemma cw_eq (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hT : ∀ i, st.T i ⊆ st.V)
    (h : Fin n → ℝ) (k : Fin m × Bool) :
    cw A st h k = fun t => w A st k.1 k.2 *
      Real.exp ((u1 A st h k.1 k.2 * t + u2 A st h k.1 / 2 * t ^ 2) / (2 * K)) := by
  funext t
  unfold cw w
  rw [u_line A st hT, mul_assoc, ← Real.exp_add]
  congr 2
  ring

noncomputable def cw1 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ)
    (k : Fin m × Bool) : ℝ :=
  w A st k.1 k.2 * (1 / (2 * K)) * u1 A st h k.1 k.2

noncomputable def cw2 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ)
    (k : Fin m × Bool) : ℝ :=
  w A st k.1 k.2 * ((1 / (2 * K)) ^ 2 * u1 A st h k.1 k.2 ^ 2
    + (1 / (2 * K)) * u2 A st h k.1)

lemma exp_quad (a b g : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => g * Real.exp ((a * t + b / 2 * t ^ 2) / (2 * K))) ∧
    deriv (fun t : ℝ => g * Real.exp ((a * t + b / 2 * t ^ 2) / (2 * K))) 0
      = g * (1 / (2 * K)) * a ∧
    deriv (deriv (fun t : ℝ => g * Real.exp ((a * t + b / 2 * t ^ 2) / (2 * K)))) 0
      = g * ((1 / (2 * K)) ^ 2 * a ^ 2 + (1 / (2 * K)) * b) := by
  refine ⟨by fun_prop, ?_⟩
  have hin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (a * t + b / 2 * t ^ 2) / (2 * K))
      ((a + b * t) / (2 * K)) t := by
    intro t
    have := (((hasDerivAt_id t).const_mul a).add
      (((hasDerivAt_id t).pow 2).const_mul (b / 2))).div_const (2 * K)
    refine this.congr_deriv ?_
    simp only [id_eq]
    push_cast
    ring
  have h1 : deriv (fun t : ℝ => g * Real.exp ((a * t + b / 2 * t ^ 2) / (2 * K))) =
      fun t => g * (Real.exp ((a * t + b / 2 * t ^ 2) / (2 * K)) * ((a + b * t) / (2 * K))) := by
    funext t
    exact (((hin t).exp).const_mul g).deriv
  rw [h1]
  refine ⟨by simp; ring, ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => (a + b * t) / (2 * K)) (b / (2 * K)) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a).div_const (2 * K)
    simpa using this
  rw [((((hin 0).exp).fun_mul h2).const_mul g).deriv]
  have e : (a * 0 + b / 2 * (0 : ℝ) ^ 2) / (2 * K) = 0 := by simp
  rw [e, Real.exp_zero]
  ring

lemma cw_facts (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hT : ∀ i, st.T i ⊆ st.V)
    (h : Fin n → ℝ) (k : Fin m × Bool) :
    Continuous (cw A st h k) ∧ ∀ ε > 0, ∀ᶠ t in 𝓝 (0 : ℝ),
      |cw A st h k t - cw A st h k 0 - (cw1 A st h k * t + cw2 A st h k / 2 * t ^ 2)|
        ≤ ε * t ^ 2 := by
  obtain ⟨hc, h1, h2⟩ := exp_quad (u1 A st h k.1 k.2) (u2 A st h k.1) (w A st k.1 k.2)
  rw [← cw_eq A st hT] at hc h1 h2
  refine ⟨hc.continuous, fun ε hε => ?_⟩
  filter_upwards [taylor2 _ hc ε hε] with t ht
  rw [h1, h2] at ht
  unfold cw1 cw2
  rwa [sub_sub, ← add_assoc]

lemma M_line (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h z : Fin n → ℝ) (t : ℝ) :
    z ⬝ᵥ (M A { st with x := st.x + t • h } *ᵥ z) =
      z ⬝ᵥ (M A st *ᵥ z) + ∑ k ∈ med A st ×ˢ (Finset.univ : Finset Bool),
        (cw A st h k t - cw A st h k 0) * (p A st k.1 ⬝ᵥ z) ^ 2 := by
  have e : ∀ s : St m n, z ⬝ᵥ (M A s *ᵥ z) = z ⬝ᵥ (W A s *ᵥ z) + z ⬝ᵥ (B A s *ᵥ z)
      + eta n * (oneV s ⬝ᵥ z) ^ 2 := by
    intro s
    rw [quad_M, add_mulVec, dotProduct_add]
  rw [e, e, quad_W, quad_W, Finset.sum_product]
  have h1 : med A { st with x := st.x + t • h } = med A st := rfl
  have h2 : B A { st with x := st.x + t • h } = B A st := rfl
  have h3 : oneV { st with x := st.x + t • h } = oneV st := rfl
  have h4 : ∀ i, p A { st with x := st.x + t • h } i = p A st i := fun _ => rfl
  rw [h1, h2, h3]
  simp only [h4, cw_zero]
  have : ∑ i ∈ med A st, ∑ σ : Bool,
        w A { st with x := st.x + t • h } i σ * (p A st i ⬝ᵥ z) ^ 2
      = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i ⬝ᵥ z) ^ 2
        + ∑ i ∈ med A st, ∑ σ : Bool,
          (cw A st h (i, σ) t - w A st i σ) * (p A st i ⬝ᵥ z) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ => by simp only [cw]; ring
  rw [this]; ring

/-! ### The potential along a line -/

lemma d2_line (φ : (Fin n → ℝ) → ℝ) (hφ : ContDiff ℝ 2 φ) (x h : Fin n → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ φ y h) x h = deriv (deriv (fun t : ℝ => φ (x + t • h))) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • h) h t := by
    intro t
    have := ((hasDerivAt_id t).smul_const h).const_add x
    simpa using this
  have h1 : deriv (fun t : ℝ => φ (x + t • h)) = fun t => fderiv ℝ φ (x + t • h) h := by
    funext t
    exact ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hψ : ContDiff ℝ 1 (fun y => fderiv ℝ φ y h) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [h1]
  have h2 : HasFDerivAt (fun y => fderiv ℝ φ y h)
      (fderiv ℝ (fun y => fderiv ℝ φ y h) x) (x + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]
    exact (hψ.differentiable (by norm_num) x).hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) (hline 0)).deriv.symm

lemma d2Phi_eq (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : Fin n → ℝ)
    (hh : ∑ j, h j ^ 2 = 1) (f : ℝ → ℝ)
    (hfdef : f = fun t => L A { st with x := st.x + t • h })
    (hf : ContDiff ℝ 2 f) (hf0 : f 0 = L A st) (hcase : L A st ≤ 1 ∨
      (deriv f 0 = 0 ∧ deriv (deriv f) 0 ≤ 0)) :
    d2Phi A st h ≤ -2 * eta n := by
  unfold d2Phi
  rw [d2_line _ (contDiff_phiAt A st)]
  have hg : (fun t : ℝ => phiAt A st (st.x + t • h)) =
      fun t => (max (f t - 1) 0) ^ 3 - eta n * ∑ j, (st.x j + t * h j) ^ 2 := by
    funext t
    rw [hfdef]
    rfl
  rw [hg]
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd' : Differentiable ℝ (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by
      rw [one_add_one_eq_two]; exact hf
    exact (contDiff_succ_iff_deriv.1 this).2.2.differentiable (by norm_num)
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ∑ j, (st.x j + t * h j) ^ 2)
      (∑ j, 2 * (st.x j + t * h j) * h j) t := by
    intro t
    refine HasDerivAt.fun_sum fun j _ => ?_
    have := (((hasDerivAt_id t).mul_const (h j)).const_add (st.x j)).pow 2
    refine this.congr_deriv ?_
    simp
  have h1 : deriv (fun t => (max (f t - 1) 0) ^ 3 - eta n * ∑ j, (st.x j + t * h j) ^ 2) =
      fun t => 3 * (max (f t - 1) 0) ^ 2 * deriv f t
        - eta n * ∑ j, 2 * (st.x j + t * h j) * h j := by
    funext t
    have a := (hasDerivAt_max_pow 1 (f t - 1)).comp t ((hfd t).hasDerivAt.sub_const 1)
    refine (HasDerivAt.sub ?_ ((hq t).const_mul (eta n))).deriv
    refine a.congr_deriv ?_
    push_cast
    ring
  rw [h1]
  have hq2 : HasDerivAt (fun t : ℝ => ∑ j, 2 * (st.x j + t * h j) * h j) 2 0 := by
    have : HasDerivAt (fun t : ℝ => ∑ j, 2 * (st.x j + t * h j) * h j)
        (∑ j, 2 * h j ^ 2) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (h j)).const_add (st.x j)).const_mul 2).mul_const
        (h j)
      refine this.congr_deriv ?_
      ring
    rwa [← Finset.mul_sum, hh, mul_one] at this
  have hcoef : HasDerivAt (fun t => 3 * (max (f t - 1) 0) ^ 2 * deriv f t)
      (3 * (max (f 0 - 1) 0) ^ 2 * deriv (deriv f) 0
        + 6 * (max (f 0 - 1) 0) * deriv f 0 ^ 2) 0 := by
    have hm : HasDerivAt (fun t => (max (f t - 1) 0) ^ 2)
        (2 * max (f 0 - 1) 0 * deriv f 0) 0 := by
      have a := (hasDerivAt_max_pow 0 (f 0 - 1)).comp (0 : ℝ) ((hfd 0).hasDerivAt.sub_const 1)
      refine a.congr_deriv ?_
      norm_num
    refine ((hm.const_mul 3).mul (hfd' 0).hasDerivAt).congr_deriv ?_
    ring
  rw [(hcoef.fun_sub (hq2.const_mul (eta n))).deriv, hf0]
  rcases hcase with hc | ⟨h0, h2⟩
  · rw [max_eq_right (by linarith : L A st - 1 ≤ 0)]
    ring_nf
    exact le_rfl
  · rw [h0]
    have := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (max (L A st - 1) 0))) h2
    nlinarith

/-! ### Choosing the direction -/

/-- extension by zero from `Fin V.card` to `Fin n` -/
noncomputable def ext (V : Finset (Fin n)) : (Fin V.card → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x j := if hj : j ∈ V then x (V.equivFin ⟨j, hj⟩) else 0
  map_add' x y := by
    funext j
    by_cases hj : j ∈ V <;> simp [hj]
  map_smul' a x := by
    funext j
    by_cases hj : j ∈ V <;> simp [hj]

lemma ext_supp (V : Finset (Fin n)) (x : Fin V.card → ℝ) : ∀ j, j ∉ V → ext V x j = 0 :=
  fun j hj => by simp [ext, hj]

lemma ext_sum (V : Finset (Fin n)) (x : Fin V.card → ℝ) (F : Fin n → ℝ → ℝ)
    (hF : ∀ j, F j 0 = 0) :
    ∑ j, F j (ext V x j) = ∑ a, F (V.equivFin.symm a).1 (x a) := by
  have h1 : ∑ j : V, F j.1 (ext V x j.1) = ∑ j, F j (ext V x j) := by
    rw [Finset.sum_coe_sort V (fun j => F j (ext V x j))]
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
      rw [ext_supp V x j hj, hF]
  rw [← h1, ← Equiv.sum_comp V.equivFin.symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have : ext V x (V.equivFin.symm a).1 = x (V.equivFin ⟨(V.equivFin.symm a).1,
      (V.equivFin.symm a).2⟩) := dif_pos (V.equivFin.symm a).2
  rw [this]
  simp

end VecBalPoly.Dev.P45

section
open VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth VecBalPoly.Dev.P45
open Matrix
open Classical

theorem VecBalPoly.chk_proposition_4_5 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), IsClean A st →
      K < (st.V.card : ℝ) → L A st ≤ 2 →
      ∀ gstar : Fin n → ℝ, ∃ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) ∧ ∑ j, h j ^ 2 = 1 ∧
        gstar ⬝ᵥ h = 0 ∧
        (∀ i, IsLarge A st i → b A st i ⬝ᵥ h = 0) ∧
        (∀ i σ, IsMedium A st i → -1 ≤ u A st i σ → gradU A st i σ ⬝ᵥ h = 0) ∧
        d2Phi A st h ≤ -2 * eta n := by
  intro m n A st hcl hs hL gstar
  have hT : ∀ i, st.T i ⊆ st.V := hcl.2.2.1
  have hK : K = 16 := rfl
  have h41 := VecBalPoly.lemma_4_1 m n A st hcl hs hL
  have hs16 : (16 : ℝ) < st.V.card := hK ▸ hs
  have hcard2 : 2 ≤ st.V.card := by
    have : 16 < st.V.card := by exact_mod_cast hs16
    omega
  have hV : st.V.Nonempty := Finset.card_pos.1 (by omega)
  set Lg := Finset.univ.filter (fun i => IsLarge A st i) with hLg
  set Ti := Finset.univ.filter (fun iσ : Fin m × Bool =>
    IsMedium A st iσ.1 ∧ -1 ≤ u A st iσ.1 iσ.2) with hTi
  rw [hK] at h41
  -- the base constraints
  let φ1 : (Fin st.V.card → ℝ) →ₗ[ℝ] (Lg → ℝ) :=
    LinearMap.pi fun i => (dotProductBilin ℝ ℝ (b A st i.1)).comp (ext st.V)
  let φ2 : (Fin st.V.card → ℝ) →ₗ[ℝ] (Ti → ℝ) :=
    LinearMap.pi fun k => (dotProductBilin ℝ ℝ (gradU A st k.1.1 k.1.2)).comp (ext st.V)
  let φ3 : (Fin st.V.card → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ gstar).comp (ext st.V)
  have dimker : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
      (φ : (Fin st.V.card → ℝ) →ₗ[ℝ] W),
      st.V.card ≤ Module.finrank ℝ (LinearMap.ker φ) + Module.finrank ℝ W := by
    intro W _ _ _ φ
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_fin_fun] at h1
    have h2 := Submodule.finrank_le (LinearMap.range φ)
    omega
  have normalise : ∀ x : Fin st.V.card → ℝ, x ≠ 0 →
      ∃ a : ℝ, ∑ j, (ext st.V (a • x)) j ^ 2 = 1 := by
    intro x hx
    set S := ∑ j, (ext st.V x) j ^ 2 with hS
    have hS' : S = ∑ a, x a ^ 2 := by
      rw [hS]
      exact ext_sum st.V x (fun _ r => r ^ 2) (fun _ => by simp)
    have hSpos : 0 < S := by
      rw [hS']
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨a, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 ha))⟩
    refine ⟨(Real.sqrt S)⁻¹, ?_⟩
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← Finset.mul_sum, ← hS, inv_pow, Real.sq_sqrt hSpos.le, inv_mul_cancel₀ hSpos.ne']
  have finish : ∀ x : Fin st.V.card → ℝ, φ1 x = 0 → φ2 x = 0 → φ3 x = 0 →
      ∑ j, (ext st.V x) j ^ 2 = 1 →
      d2Phi A st (ext st.V x) ≤ -2 * eta n →
      ∃ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) ∧ ∑ j, h j ^ 2 = 1 ∧
        gstar ⬝ᵥ h = 0 ∧
        (∀ i, IsLarge A st i → b A st i ⬝ᵥ h = 0) ∧
        (∀ i σ, IsMedium A st i → -1 ≤ u A st i σ → gradU A st i σ ⬝ᵥ h = 0) ∧
        d2Phi A st h ≤ -2 * eta n := by
    intro x e1 e2 e3 hn hd
    refine ⟨ext st.V x, ext_supp _ _, hn, e3, fun i hi => ?_, fun i σ hm hu => ?_, hd⟩
    · exact congrFun e1 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    · exact congrFun e2 ⟨(i, σ), Finset.mem_filter.2 ⟨Finset.mem_univ _, hm, hu⟩⟩
  have hfC : ∀ h : Fin n → ℝ, ContDiff ℝ 2 (fun t : ℝ => L A { st with x := st.x + t • h }) := by
    intro h
    have h1 : ContDiff ℝ 2 (fun y : Fin n → ℝ => L A { st with x := y }) :=
      (contDiff_L_all A st).of_le (WithTop.coe_le_coe.2 le_top)
    exact h1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hf0 : ∀ h : Fin n → ℝ, L A { st with x := st.x + (0 : ℝ) • h } = L A st := by
    intro h
    rw [zero_smul, add_zero]
  rcases le_or_gt (L A st) 1 with hL1 | hL1
  · set φ := φ1.prod (φ2.prod φ3) with hφ
    have hdim := dimker φ
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Module.finrank_self, Fintype.card_coe, Fintype.card_coe] at hdim
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker φ) := by
      have : (st.V.card : ℝ) ≤ (Module.finrank ℝ (LinearMap.ker φ) : ℝ) + (Lg.card + (Ti.card + 1)) := by
        exact_mod_cast hdim
      have : (0 : ℝ) < Module.finrank ℝ (LinearMap.ker φ) := by linarith
      exact_mod_cast this
    have hne : LinearMap.ker φ ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨a, ha⟩ := normalise x hx0
    have hax : φ (a • x) = 0 := by rw [map_smul, LinearMap.mem_ker.1 hx, smul_zero]
    simp only [hφ, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hax
    refine finish (a • x) hax.1 hax.2.1 hax.2.2 ha ?_
    exact d2Phi_eq A st _ ha _ rfl (hfC _) (hf0 _) (Or.inl hL1)
  · have hL0 : 0 < L A st := lt_trans one_pos hL1
    have h42 := VecBalPoly.lemma_4_2 m n A st hcl hs hL1 hL
    rw [hK] at h42
    set F := Submodule.span ℝ
      {v : st.V → ℝ | ∃ μ : ℝ, L A st / 2 ≤ μ ∧ MV A st *ᵥ v = μ • v} with hF
    obtain ⟨v, hvs, hv1, hvpos, hveig, hvgap⟩ := VecBalPoly.lemma_4_3 m n A st hV
    have hvmem : v ∈ sph st.V := ⟨hvs, hv1⟩
    have hvr : (fun j : st.V => v j.1) ∈ F := by
      refine Submodule.subset_span ⟨L A st, by linarith, ?_⟩
      rw [MV_res A st v hvs]
      funext j
      exact hveig j.1 j.2
    set bF := Module.finBasis ℝ F with hbF
    -- the vector M'[h] v
    set I := med A st ×ˢ (Finset.univ : Finset Bool) with hI
    set β : ℝ := 1 / (2 * K) with hβ
    let Y : (Fin st.V.card → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
      ∑ k ∈ I, ((w A st k.1 k.2 * β * (p A st k.1 ⬝ᵥ v)) •
        (dotProductBilin ℝ ℝ (gradU A st k.1 k.2)).comp (ext st.V)).smulRight (p A st k.1)
    have hY : ∀ x, Y x = ∑ k ∈ I, (cw1 A st (ext st.V x) k * (p A st k.1 ⬝ᵥ v)) • p A st k.1 := by
      intro x
      simp only [Y, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      change w A st k.1 k.2 * β * (p A st k.1 ⬝ᵥ v) * (gradU A st k.1 k.2 ⬝ᵥ ext st.V x) = _
      simp only [cw1, u1, hβ]; ring
    have hpsupp : ∀ i, ∀ j, j ∉ st.V → p A st i j = 0 := fun i j hj =>
      p_eq_zero A st i j (fun h => hj (hT i h))
    have hYsupp : ∀ x, ∀ j, j ∉ st.V → Y x j = 0 := by
      intro x j hj
      rw [hY, Finset.sum_apply]
      exact Finset.sum_eq_zero fun k _ => by simp [hpsupp _ j hj]
    let φ4 : (Fin st.V.card → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
      LinearMap.pi fun a => (dotProductBilin ℝ ℝ ((bF a).1)).comp
        ((LinearMap.funLeft ℝ ℝ (Subtype.val : st.V → Fin n)).comp Y)
    set φ := φ1.prod (φ2.prod (φ3.prod φ4)) with hφ
    have hdim := dimker φ
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi, Module.finrank_self, Module.finrank_fin_fun,
      Fintype.card_coe, Fintype.card_coe] at hdim
    have hbig : 5 / 16 * (st.V.card : ℝ) < Module.finrank ℝ (LinearMap.ker φ) := by
      have : (st.V.card : ℝ) ≤ (Module.finrank ℝ (LinearMap.ker φ) : ℝ) +
          (Lg.card + (Ti.card + (1 + Module.finrank ℝ F))) := by
        exact_mod_cast hdim
      linarith
    -- the restricted trace lemma
    let g' : Fin m × Bool → Fin st.V.card → ℝ := fun k a =>
      gradU A st k.1 k.2 (st.V.equivFin.symm a).1
    let cU : Fin m × Bool → ℝ := fun k => w A st k.1 k.2 * β ^ 2 * (p A st k.1 ⬝ᵥ v) ^ 2
    let cD : Fin m × Bool → ℝ := fun k =>
      w A st k.1 k.2 * β * (p A st k.1 ⬝ᵥ v) ^ 2 / st.r k.1 ^ 2
    let U : Matrix (Fin st.V.card) (Fin st.V.card) ℝ := ∑ k ∈ I, cU k • vecMulVec (g' k) (g' k)
    let δ : Fin n → ℝ := fun j => ∑ k ∈ I, cD k * p A st k.1 j
    have hβ0 : 0 ≤ β := by rw [hβ, hK]; norm_num
    have hcU : ∀ k, 0 ≤ cU k := fun k =>
      mul_nonneg (mul_nonneg (w_nonneg ..) (sq_nonneg _)) (sq_nonneg _)
    have hcD : ∀ k, 0 ≤ cD k := fun k =>
      div_nonneg (mul_nonneg (mul_nonneg (w_nonneg ..) hβ0) (sq_nonneg _)) (sq_nonneg _)
    have hδ : ∀ j, 0 ≤ δ j := fun j =>
      Finset.sum_nonneg fun k _ => mul_nonneg (hcD k) (p_nonneg ..)
    have hUpsd : U.PosSemidef := by
      refine posSemidef_sum I fun k _ => ?_
      refine PosSemidef.smul ?_ (hcU k)
      have := posSemidef_vecMulVec_self_star (g' k)
      rwa [star_trivial] at this
    have hUjj : ∀ a, U a a ≤ 1 / 16 * δ (st.V.equivFin.symm a).1 := by
      intro a
      simp only [U, δ, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hmed : IsMedium A st k.1 := (mem_med A st _).1 (Finset.mem_product.1 hk).1
      have h45 := (VecBalPoly.eq_4_5 m n A st hcl k.1 k.2 hmed).2.2.2.1 (st.V.equivFin.symm a).1
      rw [← sq]
      refine le_trans (mul_le_mul_of_nonneg_left h45 (hcU k)) (le_of_eq ?_)
      simp only [cU, cD, hβ, hK]
      ring
    have hSpsd : ((5 : ℝ) • U).PosSemidef := hUpsd.smul (by norm_num)
    have hSjj : ∀ a, ((5 : ℝ) • U) a a ≤ 5 / 16 * δ (st.V.equivFin.symm a).1 := by
      intro a
      rw [Matrix.smul_apply, smul_eq_mul]
      have := hUjj a
      linarith
    obtain ⟨x, hx, hx0, hq⟩ := VecBalPoly.lemma_4_4 st.V.card ((5 : ℝ) • U)
      (fun a => δ (st.V.equivFin.symm a).1) (5 / 16) hSpsd (fun a => hδ _) (by norm_num) hSjj
      (LinearMap.ker φ) hbig
    obtain ⟨a, ha⟩ := normalise x hx0
    set x' := a • x with hx'
    set h := ext st.V x' with hh
    have hax : φ x' = 0 := by rw [hx', map_smul, LinearMap.mem_ker.1 hx, smul_zero]
    simp only [hφ, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hax
    refine finish x' hax.1 hax.2.1 hax.2.2.1 ha ?_
    have hq' : x' ⬝ᵥ (((5 : ℝ) • U - diagonal (fun a => δ (st.V.equivFin.symm a).1)) *ᵥ x') ≤ 0 := by
      rw [hx', quad_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hq
    -- translate the quadratic forms
    have hgh : ∀ k, g' k ⬝ᵥ x' = u1 A st h k.1 k.2 := by
      intro k
      have hg0 : ∀ j, j ∉ st.V → gradU A st k.1 k.2 j = 0 := fun j hj => by simp [gradU, hj]
      have := ext_sum st.V x' (fun j r => gradU A st k.1 k.2 j * r) (fun _ => by simp)
      exact this.symm
    have hUq : x' ⬝ᵥ (U *ᵥ x') = ∑ k ∈ I, cU k * u1 A st h k.1 k.2 ^ 2 := by
      simp only [U, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : x' ⬝ᵥ (vecMulVec (g' k) (g' k) *ᵥ x') = (g' k ⬝ᵥ x') ^ 2 := by
        have e : vecMulVec (g' k) (g' k) *ᵥ x' = (g' k ⬝ᵥ x') • g' k := by
          funext i
          simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [e, dotProduct_smul, smul_eq_mul, dotProduct_comm x']; ring
      rw [this, hgh]
    have hDq : x' ⬝ᵥ (diagonal (fun a => δ (st.V.equivFin.symm a).1) *ᵥ x')
        = ∑ k ∈ I, cD k * ∑ j, p A st k.1 j * h j ^ 2 := by
      have e1 : x' ⬝ᵥ (diagonal (fun a => δ (st.V.equivFin.symm a).1) *ᵥ x')
          = ∑ j, δ j * h j ^ 2 := by
        rw [hh, ext_sum st.V x' (fun j r => δ j * r ^ 2) (fun _ => by simp)]
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [e1]
      simp only [δ, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have hUD : 5 * (∑ k ∈ I, cU k * u1 A st h k.1 k.2 ^ 2)
        - ∑ k ∈ I, cD k * ∑ j, p A st k.1 j * h j ^ 2 ≤ 0 := by
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, hUq, hDq] at hq'
      exact hq'
    -- the vector y = M'[h] v
    set y := Y x' with hy
    have hys : ∀ j, j ∉ st.V → y j = 0 := hYsupp x'
    have hydot : ∀ z : Fin n → ℝ,
        z ⬝ᵥ y = ∑ k ∈ I, cw1 A st h k * (p A st k.1 ⬝ᵥ v) * (p A st k.1 ⬝ᵥ z) := by
      intro z
      rw [hy, hY, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm z, hh]
    have horthF : ∀ f ∈ F, f ⬝ᵥ (fun j : st.V => y j.1) = 0 := by
      intro f hf
      set ψ : (st.V → ℝ) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ).flip (fun j : st.V => y j.1) with hψ
      have h1 : ψ.comp F.subtype = 0 := by
        refine bF.ext fun i => ?_
        have h2 := congrFun hax.2.2.2 i
        exact h2
      exact LinearMap.congr_fun h1 ⟨f, hf⟩
    have hyv : v ⬝ᵥ y = 0 := by
      rw [← dot_res st.V v y hys]
      exact horthF _ hvr
    have hyW : ∑ j, y j ^ 2 ≤ L A st * ∑ k ∈ I, cU k * u1 A st h k.1 k.2 ^ 2 := by
      set Z := ∑ j, y j ^ 2 with hZ
      set T := ∑ k ∈ I, cU k * u1 A st h k.1 k.2 ^ 2 with hTT
      have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => mul_nonneg (hcU k) (sq_nonneg _)
      set W2 := ∑ k ∈ I, w A st k.1 k.2 * (p A st k.1 ⬝ᵥ y) ^ 2 with hW2
      have hW2L : W2 ≤ L A st * Z := by
        have e : W2 = y ⬝ᵥ (W A st *ᵥ y) := by
          rw [quad_W, hW2, hI, Finset.sum_product]
        rw [e]
        have h1 := quad_le_L A st y hys
        rw [quad_M, add_mulVec, dotProduct_add] at h1
        have := quad_B_nonneg A st y
        have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ y))
        linarith
      have hCS : Z ^ 2 ≤ T * W2 := by
        have e : Z = ∑ k ∈ I, (Real.sqrt (w A st k.1 k.2) * β * (p A st k.1 ⬝ᵥ v)
            * u1 A st h k.1 k.2) * (Real.sqrt (w A st k.1 k.2) * (p A st k.1 ⬝ᵥ y)) := by
          rw [hZ, ← dot_self_sq, hydot y]
          refine Finset.sum_congr rfl fun k _ => ?_
          have := Real.mul_self_sqrt (w_nonneg A st k.1 k.2)
          simp only [cw1, ← hβ]
          linear_combination
            (-(β * (p A st k.1 ⬝ᵥ v) * u1 A st h k.1 k.2 * (p A st k.1 ⬝ᵥ y))) * this
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq I
          (fun k => Real.sqrt (w A st k.1 k.2) * β * (p A st k.1 ⬝ᵥ v) * u1 A st h k.1 k.2)
          (fun k => Real.sqrt (w A st k.1 k.2) * (p A st k.1 ⬝ᵥ y))
        rw [← e] at h1
        refine le_trans h1 (le_of_eq ?_)
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [cU, mul_pow, Real.sq_sqrt (w_nonneg A st k.1 k.2)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_pow, Real.sq_sqrt (w_nonneg A st k.1 k.2)]
      rcases hZ0.eq_or_lt with h0 | hpos
      · rw [← h0]; exact mul_nonneg hL0.le hT0
      · have h2 : Z * Z ≤ (L A st * T) * Z := by
          have := mul_le_mul_of_nonneg_left hW2L hT0
          nlinarith
        exact le_of_mul_le_mul_right h2 hpos
    -- perturbation
    have hLq : ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := fun z hz => quad_le_L A st z hz
    have hvM : v ⬝ᵥ (M A st *ᵥ v) = L A st := by
      rw [dot_eig_supp A st v v _ hvs hveig, dot_self_sq, hv1, mul_one]
    have hpert := perturb I st.V (M A st) (L A st) (eta n) v y (fun k => p A st k.1)
      (cw A st h) (cw1 A st h) (cw2 A st h)
      (fun t => L A { st with x := st.x + t • h }) hL0 (eta_pos_of st.V hV) hvmem hvM
      (by
        intro z hz hzv α
        have h1 : z ⬝ᵥ (M A st *ᵥ v) = 0 := by
          rw [dot_eig_supp A st v z _ hz hveig, hzv, mul_zero]
        have h2 : v ⬝ᵥ (M A st *ᵥ z) = 0 := by rw [dot_M_comm, h1]
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hvM, h1, h2]
        ring)
      (by
        intro z hz hzv
        have := hvgap hcard2 z hz hzv
        linarith)
      (by
        intro z hz
        refine spec_bound A st (L A st) hL0 hLq z y hz hys (fun e μ hμ he => ?_)
        exact horthF e (Submodule.subset_span ⟨μ, hμ, he⟩))
      hydot hyv
      (fun k => (cw_facts A st hT h k).1)
      (fun k => (cw_facts A st hT h k).2)
      (by
        intro t
        obtain ⟨z, hz, _, hzval, _⟩ := exists_L_max A { st with x := st.x + t • h } hV
        refine ⟨z, hz, ?_⟩
        rw [← hzval, M_line])
      (by
        intro t z hz
        rw [← M_line]
        have := quad_le_L A { st with x := st.x + t • h } z hz.1
        rwa [hz.2, mul_one] at this)
      (hf0 h) (hfC h)
    refine d2Phi_eq A st h ha _ rfl (hfC h) (hf0 h) (Or.inr ⟨hpert.1, le_trans hpert.2 ?_⟩)
    have e1 : ∑ k ∈ I, cw2 A st h k * (p A st k.1 ⬝ᵥ v) ^ 2 =
        (∑ k ∈ I, cU k * u1 A st h k.1 k.2 ^ 2)
          - ∑ k ∈ I, cD k * ∑ j, p A st k.1 j * h j ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [cw2, u2, cU, cD, ← hβ]
      ring
    have e2 : 4 / L A st * ∑ j, y j ^ 2 ≤ 4 * ∑ k ∈ I, cU k * u1 A st h k.1 k.2 ^ 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left hyW (div_nonneg (by norm_num) hL0.le))
        (le_of_eq ?_)
      field_simp
    rw [e1]
    linarith

end
end

theorem solution : type_of% @VecBalPoly.chk_proposition_4_5 := @VecBalPoly.chk_proposition_4_5
