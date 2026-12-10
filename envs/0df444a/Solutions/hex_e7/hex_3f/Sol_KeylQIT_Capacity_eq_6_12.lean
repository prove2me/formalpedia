-- Prove2me | solution 1 for KeylQIT.Capacity.eq_6_12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T00:49:23.612973+00:00
-- url     : https://prove2.me/submissions/4c79ed53-7111-4c19-806d-bbebfa679e25

import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped ENNReal NNReal
open scoped Matrix ENNReal NNReal ComplexOrder

noncomputable section

namespace KeylQIT.Capacity

/-- `±1` sign of a bit. -/
def k612sgn (b : Bool) : ℂ := if b then 1 else -1

/-- Pinching of an operator on `ℂ^κ ⊗ ℂ^n` to the blocks diagonal in the `κ` index. -/
def k612mask {κ : Type*} [DecidableEq κ] {n : ℕ} (Y : Matrix (κ × Fin n) (κ × Fin n) ℂ) :
    Matrix (κ × Fin n) (κ × Fin n) ℂ := fun p q => if p.1 = q.1 then Y p q else 0

theorem k612_sgn_mul_self (b : Bool) : k612sgn b * k612sgn b = 1 := by
  cases b <;> simp [k612sgn]

theorem k612_sum_sgn {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ) :
    ∑ s : κ → Bool, k612sgn (s a) * k612sgn (s b) =
      if a = b then (Fintype.card (κ → Bool) : ℂ) else 0 := by
  split_ifs with hab
  · subst hab; simp [k612_sgn_mul_self]
  · refine Finset.sum_involution (fun s _ => Function.update s a (!s a)) ?_ ?_ (by simp) ?_
    · intro s _
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hab)]
      cases s a <;> cases s b <;> simp [k612sgn]
    · intro s _ _ h
      have := congrFun h a
      simp at this
    · intro s _
      funext x
      by_cases hx : x = a
      · subst hx; simp
      · simp [Function.update_of_ne hx]

/-- The diagonal sign unitary `D_s`. -/
def k612D {κ : Type*} [DecidableEq κ] {n : ℕ} (s : κ → Bool) :
    Matrix (κ × Fin n) (κ × Fin n) ℂ := Matrix.diagonal fun p => k612sgn (s p.1)

theorem k612_mask_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Y : Matrix (κ × Fin n) (κ × Fin n) ℂ) :
    k612mask Y = ((Fintype.card (κ → Bool) : ℂ)⁻¹) • ∑ s : κ → Bool, k612D (n := n) s * Y * k612D (n := n) s := by
  ext p q
  have hc : (Fintype.card (κ → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [k612mask, k612D, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  have : ∑ s : κ → Bool, k612sgn (s p.1) * Y p q * k612sgn (s q.1) =
      Y p q * ∑ s : κ → Bool, k612sgn (s p.1) * k612sgn (s q.1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [this, k612_sum_sgn]
  split_ifs with h
  · field_simp
  · simp

theorem k612_D_conj {κ : Type*} [DecidableEq κ] {n : ℕ} (s : κ → Bool) :
    (k612D (n := n) s)ᴴ = k612D s := by
  rw [k612D, Matrix.diagonal_conjTranspose]
  congr 1; funext p; by_cases h : s p.1 <;> simp [k612sgn, h]

theorem k612_D_sq {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (s : κ → Bool) :
    k612D (n := n) s * k612D (n := n) s = 1 := by
  rw [k612D, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext p; exact k612_sgn_mul_self _

theorem k612_norm_D {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ} (s : κ → Bool) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (k612D (n := n) s)‖ ≤ 1 := by
  set x : EuclideanSpace ℂ (κ × Fin n) →L[ℂ] EuclideanSpace ℂ (κ × Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (k612D (n := n) s) with hx
  have h : ‖star x * x‖ = ‖x‖ * ‖x‖ :=
    CStarRing.norm_star_mul_self (E := EuclideanSpace ℂ (κ × Fin n) →L[ℂ] EuclideanSpace ℂ (κ × Fin n))
  have h1 : star x * x = 1 := by
    rw [show star x = Matrix.toEuclideanCLM (𝕜 := ℂ) (star (k612D (n := n) s)) from
      (map_star _ _).symm, ← map_mul, Matrix.star_eq_conjTranspose, k612_D_conj, k612_D_sq,
      map_one]
  rw [h1] at h
  have h2 : ‖(1 : EuclideanSpace ℂ (κ × Fin n) →L[ℂ] EuclideanSpace ℂ (κ × Fin n))‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg x]

theorem k612_opNorm_mask {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Y : Matrix (κ × Fin n) (κ × Fin n) ℂ) : opNorm (k612mask Y) ≤ opNorm Y := by
  unfold opNorm
  rw [k612_mask_eq, map_smul, map_sum, norm_smul]
  have hc : (0 : ℝ) < Fintype.card (κ → Bool) := by exact_mod_cast Fintype.card_pos
  have hb : ‖∑ s : κ → Bool, Matrix.toEuclideanCLM (𝕜 := ℂ) (k612D (n := n) s * Y * k612D (n := n) s)‖ ≤
      Fintype.card (κ → Bool) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ s : κ → Bool,
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (k612D (n := n) s * Y * k612D (n := n) s)‖ ≤
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y‖ := by
      intro s
      rw [map_mul, map_mul]
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
      have := k612_norm_D (n := n) s
      have hY := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) Y)
      have hd := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (k612D (n := n) s))
      calc _ ≤ 1 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y‖ * 1 := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun s _ => this s).trans ?_
    simp
  rw [norm_inv, Complex.norm_natCast]
  calc (Fintype.card (κ → Bool) : ℝ)⁻¹ * ‖∑ s : κ → Bool, _‖
      ≤ (Fintype.card (κ → Bool) : ℝ)⁻¹ * (Fintype.card (κ → Bool) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Y‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by field_simp

theorem k612_mask_psd {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Y : Matrix (κ × Fin n) (κ × Fin n) ℂ) (hY : Y.PosSemidef) : (k612mask Y).PosSemidef := by
  set P : κ → Matrix (κ × Fin n) (κ × Fin n) ℂ :=
    fun a => Matrix.diagonal fun p => if p.1 = a then 1 else 0 with hP
  have hPc : ∀ a, (P a)ᴴ = P a := by
    intro a; rw [hP, Matrix.diagonal_conjTranspose]; congr 1; funext p; by_cases h : p.1 = a <;> simp [h]
  have : k612mask Y = ∑ a, (P a)ᴴ * Y * P a := by
    ext p q
    simp only [hP, k612mask, Matrix.sum_apply, Matrix.mul_diagonal]
    by_cases h : p.1 = q.1
    · rw [if_pos h, Finset.sum_eq_single p.1 (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [h]
    · rw [if_neg h]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      by_cases hb : p.1 = b
      · subst hb; simp [Ne.symm h]
      · simp [hb]
  rw [this]
  exact Matrix.posSemidef_sum _ fun a _ => hY.conjTranspose_mul_mul_same _

/-- Diagonal matrices as a star subalgebra. -/
def k612diag (κ : Type*) [Fintype κ] [DecidableEq κ] : StarSubalgebra ℂ (Matrix κ κ ℂ) where
  carrier := {M | ∀ i j, i ≠ j → M i j = 0}
  mul_mem' {M M'} hM hM' i j hij := by
    simp only [Set.mem_ofPred_eq] at hM hM'
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i = k
    · subst hk; rw [hM' i j hij, mul_zero]
    · rw [hM i k hk, zero_mul]
  add_mem' {M M'} hM hM' i j hij := by
    simp only [Set.mem_ofPred_eq] at hM hM'
    rw [Matrix.add_apply, hM i j hij, hM' i j hij, add_zero]
  algebraMap_mem' r i j hij := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne hij]
  star_mem' {M} hM i j hij := by
    simp only [Set.mem_ofPred_eq] at hM
    rw [Matrix.star_apply, hM j i (Ne.symm hij), star_zero]

theorem k612_piKron_single {ι : Type*} [DecidableEq ι] {N : ℕ} (a b : Fin N → ι) :
    piKron (fun k => Matrix.single (a k) (b k) (1 : ℂ)) = Matrix.single a b 1 := by
  ext i j
  simp only [piKron, Matrix.single_apply]
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, ¬ (a k = i k ∧ b k = j k) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

theorem k612_cl_le_diag (d : ℕ) : classicalAlg d ≤ k612diag (Fin d) := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨v, rfl⟩ i j hij
  exact Matrix.diagonal_apply_ne _ hij

theorem k612_algPow_le_diag (N : ℕ) : algPow (classicalAlg 2) N ≤ k612diag (Fin N → Fin 2) := by
  refine StarAlgebra.adjoin_le ?_
  rintro _ ⟨Y, hY, rfl⟩ i j hij
  obtain ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
    by_contra h; push Not at h; exact hij (funext h)
  exact Finset.prod_eq_zero (Finset.mem_univ k) (k612_cl_le_diag 2 (hY k) _ _ hk)

theorem k612_diag_mem (N : ℕ) (M : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (hM : M ∈ k612diag (Fin N → Fin 2)) : M ∈ algPow (classicalAlg 2) N := by
  have hM' : ∀ i j, i ≠ j → M i j = 0 := hM
  have hsum : M = ∑ a, M a a • Matrix.single a a (1 : ℂ) := by
    ext i j
    rw [Matrix.sum_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun b _ hb => by
        simp [Matrix.single_apply]; intro h; exact absurd h hb)
        (by simp)]
      simp
    · rw [hM' i j hij]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
      split_ifs with h
      · exact absurd (h.1.symm.trans h.2) hij
      · simp
  rw [hsum]
  refine sum_mem fun a _ => SMulMemClass.smul_mem _ ?_
  rw [← k612_piKron_single]
  refine StarAlgebra.subset_adjoin _ _ ⟨_, fun k => ?_, rfl⟩
  refine StarAlgebra.subset_adjoin _ _ ⟨Pi.single (a k) 1, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    by_cases h : x = a k
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [Matrix.single_apply, Matrix.diagonal_apply_ne _ hxy]
    intro h1 h2; exact hxy (h1.symm.trans h2)

theorem k612_algPow_mono (N : ℕ) : algPow (classicalAlg 2) N ≤ algPow (quantumAlg 2) N := by
  refine StarAlgebra.adjoin_mono ?_
  rintro _ ⟨Y, _, rfl⟩
  exact ⟨Y, fun k => by simp [quantumAlg], rfl⟩

theorem k612_tensorPow_id (N : ℕ) :
    tensorPow N (LinearMap.id : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) =
      LinearMap.id := by
  refine LinearMap.ext fun X => ?_
  simp only [tensorPow, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_coe, id_eq,
    k612_piKron_single]
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-- Pinching to the diagonal. -/
def k612pinch (κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix κ κ ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun Y := Matrix.diagonal fun a => Y a a
  map_add' X Y := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c X := by ext i j; by_cases h : i = j <;> simp [h]

theorem k612_ampliate_pinch {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (n : ℕ) (L : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (X : Matrix (ι × Fin n) (ι × Fin n) ℂ) :
    ampliate n (k612pinch κ ∘ₗ L) X = k612mask (ampliate n L X) := by
  ext p q
  simp only [ampliate, k612mask, LinearMap.coe_comp, Function.comp_apply, k612pinch,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem k612_ampliate_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*}
    (n : ℕ) (L L' : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix (ι × Fin n) (ι × Fin n) ℂ) :
    ampliate n (L - L') X = ampliate n L X - ampliate n L' X := by
  ext p q; simp [ampliate]

theorem k612_ampliate_id {ι : Type*} (n : ℕ) (X : Matrix (ι × Fin n) (ι × Fin n) ℂ) :
    ampliate n LinearMap.id X = X := by
  ext p q; simp [ampliate, blockOf]

theorem k612_mask_sub {κ : Type*} [DecidableEq κ] {n : ℕ}
    (A B : Matrix (κ × Fin n) (κ × Fin n) ℂ) : k612mask (A - B) = k612mask A - k612mask B := by
  ext p q; simp only [k612mask, Matrix.sub_apply]; split_ifs <;> simp

theorem k612_mask_fix (N n : ℕ) (X : Matrix ((Fin N → Fin 2) × Fin n) ((Fin N → Fin 2) × Fin n) ℂ)
    (hX : InAmpliation (algPow (classicalAlg 2) N) n X) : k612mask X = X := by
  ext p q
  simp only [k612mask]
  split_ifs with h
  · rfl
  · exact (k612_algPow_le_diag N (hX p.2 q.2) p.1 q.1 h).symm

theorem k612_channel_E {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] (N : ℕ) (A₂ : ObsAlg ι₂)
    (E : Matrix ι₂ ι₂ ℂ →ₗ[ℂ] Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
    (hE : IsChannel A₂ (algPow (quantumAlg 2) N) E) :
    IsChannel A₂ (algPow (classicalAlg 2) N) (k612pinch _ ∘ₗ E) := by
  refine ⟨fun X _ => k612_diag_mem N _ (fun i j hij => ?_), fun n X hX hpsd => ?_, ?_⟩
  · simp [k612pinch, Matrix.diagonal_apply_ne _ hij]
  · rw [k612_ampliate_pinch]; exact k612_mask_psd _ (hE.2.1 n X hX hpsd)
  · simp only [LinearMap.coe_comp, Function.comp_apply, hE.2.2, k612pinch, LinearMap.coe_mk,
      AddHom.coe_mk]
    ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem k612_channel_D {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] (N : ℕ) (A₁ : ObsAlg ι₁)
    (D : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ] Matrix ι₁ ι₁ ℂ)
    (hD : IsChannel (algPow (quantumAlg 2) N) A₁ D) :
    IsChannel (algPow (classicalAlg 2) N) A₁ D :=
  ⟨fun X hX => hD.1 X (k612_algPow_mono N hX),
    fun n X hX hpsd => hD.2.1 n X (fun k l => k612_algPow_mono N (hX k l)) hpsd, hD.2.2⟩

theorem k612_cb (N : ℕ) (L : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ →ₗ[ℂ]
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    cbNorm (algPow (classicalAlg 2) N) (k612pinch _ ∘ₗ L - tensorPow N LinearMap.id) ≤
      cbNorm (algPow (quantumAlg 2) N) (L - tensorPow N LinearMap.id) := by
  rw [k612_tensorPow_id]
  refine iSup_le fun n => iSup_le fun X => iSup_le fun hX => iSup_le fun hX1 => ?_
  refine le_iSup_of_le n (le_iSup_of_le X (le_iSup_of_le
    (fun k l => k612_algPow_mono N (hX k l)) (le_iSup_of_le hX1 ?_)))
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ampliate n (k612pinch _ ∘ₗ L - LinearMap.id) X =
      k612mask (ampliate n (L - LinearMap.id) X) := by
    rw [k612_ampliate_sub, k612_ampliate_pinch, k612_ampliate_id, k612_ampliate_sub,
      k612_ampliate_id, k612_mask_sub, k612_mask_fix N n X hX]
  rw [e]
  exact k612_opNorm_mask _

theorem k612_delta {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) (N : ℕ) :
    errorDelta A₁ A₂ T (algPow (classicalAlg 2) N) (algPow (classicalAlg 2) N)
        (tensorPow N LinearMap.id) ≤
      errorDelta A₁ A₂ T (algPow (quantumAlg 2) N) (algPow (quantumAlg 2) N)
        (tensorPow N LinearMap.id) := by
  refine le_iInf fun E => le_iInf fun D => le_iInf fun hE => le_iInf fun hD => ?_
  refine (iInf_le_of_le (k612pinch _ ∘ₗ E) (iInf_le_of_le D (iInf_le_of_le
    (k612_channel_E N A₂ E hE) (iInf_le_of_le (k612_channel_D N A₁ D hD) le_rfl)))).trans ?_
  rw [LinearMap.comp_assoc]
  exact k612_cb N _

theorem k612_main {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ) :
    quantumCapacity A₁ A₂ T ≤ classicalCapacity A₁ A₂ T := by
  unfold quantumCapacity classicalCapacity capacityAlg capacity
  refine iSup₂_le fun c hc => le_iSup₂_of_le c ?_ le_rfl
  intro M N hM hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hc M N hM hlim)
    (fun _ => bot_le) (fun j => k612_delta _ _ _ _)

end KeylQIT.Capacity

open KeylQIT.Capacity in
theorem solution {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
    (A₁ : ObsAlg ι₁) (A₂ : ObsAlg ι₂) (T : Matrix ι₁ ι₁ ℂ →ₗ[ℂ] Matrix ι₂ ι₂ ℂ)
    (_hT : IsChannel A₁ A₂ T) :
    quantumCapacity A₁ A₂ T ≤ classicalCapacity A₁ A₂ T :=
  k612_main A₁ A₂ T
