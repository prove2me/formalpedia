-- Prove2me | solution 1 for VecBalPoly.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:48.611734+00:00
-- url     : https://prove2.me/submissions/a7267d7b-9018-4a7f-96c2-690a31fcfba3

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L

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

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

theorem VecBalPoly.chk_lemma_4_3 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n), st.V.Nonempty →
      ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
        (∀ j ∈ st.V, 0 < v j) ∧ (∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j) ∧
        (2 ≤ st.V.card → ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) → z ⬝ᵥ v = 0 →
          z ⬝ᵥ (M A st *ᵥ z) ≤ (L A st - eta n) * ∑ j, z j ^ 2) := by
  intro m n A st hV
  obtain ⟨v, hs, h1, hpos, heig⟩ := exists_top A st hV
  exact ⟨v, hs, h1, hpos, heig, fun _ z hz hzv => gap A st hV v hs h1 hpos heig z hz hzv⟩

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

theorem solution : type_of% @VecBalPoly.chk_lemma_4_3 := @VecBalPoly.chk_lemma_4_3
