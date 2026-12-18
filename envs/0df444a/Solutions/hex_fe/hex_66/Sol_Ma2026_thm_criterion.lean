-- Prove2me | solution 1 for Ma2026.thm_criterion
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:25:22.591745+00:00
-- url     : https://prove2.me/submissions/03cf2886-c215-4ba3-ad3d-ea7047742183

import Theorems.hex_ec.hex_16.Thm_Ma2026_omega_props
import Theorems.hex_82.hex_65.Thm_Ma2026_phi_half

open Matrix Ma2026

variable {n : Type*} [Fintype n]

private lemma outer_psd (v : n → ℝ) : (vecMulVec v v).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star v

private lemma small_outer [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef)
    {v : n → ℝ} (hv : v ∈ LinearMap.range A.mulVecLin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ δ → (A - t • vecMulVec v v).PosSemidef := by
  obtain ⟨x, hx⟩ := hv
  change A *ᵥ x = v at hx
  have hx' : x ᵥ* A = v := by
    rw [← mulVec_transpose, (isHermitian_iff_isSymm.mp hA.1).eq, hx]
  have hxv : 0 ≤ x ⬝ᵥ v := by simpa [hx] using hA.dotProduct_mulVec_nonneg x
  have hp : 0 < x ⬝ᵥ v + 1 := by positivity
  refine ⟨1 / (x ⬝ᵥ v + 1), by positivity, fun t ht hδ => ?_⟩
  have ht' : 0 ≤ t * (1 - t * (x ⬝ᵥ v)) :=
    mul_nonneg ht (by linarith [(le_div_iff₀ hp).mp hδ])
  have h := (hA.conjTranspose_mul_mul_same (1 - t • vecMulVec x v)).add
    ((outer_psd v).smul ht')
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, conjTranspose_vecMulVec,
    star_trivial, star_trivial, star_trivial, sub_mul, one_mul, smul_mul_assoc,
    vecMulVec_mul, hx', mul_sub, mul_one, mul_smul_comm, sub_mul, mul_vecMulVec,
    hx, smul_mul_assoc, vecMulVec_mul_vecMulVec, vecMulVec_smul, dotProduct_comm v x] at h
  convert h using 1
  module

private lemma phi_sub (J H D : Matrix n n ℝ) : Phi J (H - D) = Phi J H - Phi J D := by
  simp only [Phi, mul_sub, sub_mul, smul_sub, smul_add]
  abel

private lemma phi_psd (J : Matrix n n ℝ) {D : Matrix n n ℝ} (hD : D.PosSemidef) :
    (Phi J D).PosSemidef := by
  have h := hD.conjTranspose_mul_mul_same J
  rw [conjTranspose_eq_transpose_of_trivial] at h
  exact (hD.add h).smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma phi_fixed [DecidableEq n] (J H : Matrix n n ℝ) (hJ : J * J = -1) :
    Phi J (Phi J H) = Phi J H := by
  have hT : Jᵀ * Jᵀ = -1 := by rw [← transpose_mul, hJ, transpose_neg, transpose_one]
  have he : Jᵀ * (Jᵀ * H * J) * J = H := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT, Matrix.mul_assoc _ J J, hJ]
    simp
  simp only [Phi, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, he]
  module

private lemma symm_dot {A : Matrix n n ℝ} (hA : A.PosSemidef) (x y : n → ℝ) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  simpa only [(isHermitian_iff_isSymm.mp hA.1).eq] using dotProduct_transpose_mulVec A x y

private lemma range_of_sub {A D : Matrix n n ℝ} (hA : A.PosSemidef)
    (hD : D.PosSemidef) (h : (A - (1 / 2 : ℝ) • D).PosSemidef) (v : n → ℝ) :
    D *ᵥ v ∈ LinearMap.range A.mulVecLin := by
  have hk (x : n → ℝ) (hx : A *ᵥ x = 0) : D *ᵥ x = 0 := by
    have h₁ := h.dotProduct_mulVec_nonneg x
    rw [sub_mulVec, hx, zero_sub, smul_mulVec, dotProduct_neg, dotProduct_smul,
      smul_eq_mul] at h₁
    exact (hD.dotProduct_mulVec_zero_iff x).mp (by linarith [hD.dotProduct_mulVec_nonneg x])
  have hsup : LinearMap.range A.mulVecLin ⊔ LinearMap.ker A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_disjoint _ _ A.mulVecLin.finrank_range_add_finrank_ker.ge
    rw [Submodule.disjoint_def]
    rintro x ⟨y, hy⟩ hx
    change A *ᵥ y = x at hy
    change A *ᵥ x = 0 at hx
    apply dotProduct_self_eq_zero.mp
    calc x ⬝ᵥ x = x ⬝ᵥ A *ᵥ y := by rw [hy]
      _ = 0 := by rw [symm_dot hA, hx, dotProduct_zero]
  have hv : D *ᵥ v ∈ LinearMap.range A.mulVecLin ⊔ LinearMap.ker A.mulVecLin := by
    rw [hsup]; trivial
  obtain ⟨_, ⟨y, rfl⟩, z, hz, he⟩ := Submodule.mem_sup.mp hv
  change A *ᵥ z = 0 at hz
  change A *ᵥ y + z = D *ᵥ v at he
  have hz' := congrArg (fun w => z ⬝ᵥ w) he
  rw [dotProduct_add, symm_dot hA, hz, dotProduct_zero, zero_add, symm_dot hD,
    hk z hz, dotProduct_zero, dotProduct_self_eq_zero] at hz'
  exact ⟨y, by simpa [hz'] using he⟩

private lemma phi_dominates {J H K : Matrix n n ℝ} (hK : (Phi J K).PosSemidef)
    (h : (H - K).PosSemidef) : (Phi J H - (1 / 2 : ℝ) • (H - K)).PosSemidef := by
  have hh := hK.add (phi_half J (H - K) h)
  rwa [phi_sub, ← add_sub_assoc, add_sub_cancel] at hh

theorem solution (mA mB : ℕ) (H : Matrix (Idx mA mB) (Idx mA mB) ℝ) (hH : InK mA mB H) :
    (∀ H' : Matrix (Idx mA mB) (Idx mA mB) ℝ, InK mA mB H' → (H - H').PosSemidef → H' = H) ↔
      LinearMap.range (Phi (OmegaAB mA mB) H).mulVecLin ⊓
        LinearMap.range (Phi (OmegaTilde mA mB) H).mulVecLin = ⊥ := by
  constructor
  · intro hmin
    rw [Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨a, ha, h₁⟩ := small_outer hH.2.1 hv.1
    obtain ⟨b, hb, h₂⟩ := small_outer hH.2.2 hv.2
    let t := min a b
    have ht : 0 < t := lt_min ha hb
    let D := t • vecMulVec v v
    have hD : D.PosSemidef := (outer_psd v).smul ht.le
    have hJ : OmegaAB mA mB * OmegaAB mA mB = -1 := by
      rw [OmegaAB, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
      simp [(omega_props mA).2, (omega_props mB).2]
    have hJ' : OmegaTilde mA mB * OmegaTilde mA mB = -1 := by
      rw [OmegaTilde, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
      simp [(omega_props mA).2, (omega_props mB).2]
    have hK : InK mA mB (H - D) := by
      refine ⟨hH.1.sub (isHermitian_iff_isSymm.mp hD.1), ?_, ?_⟩
      · have h := phi_psd (OmegaAB mA mB) (h₁ t ht.le (min_le_left _ _))
        rwa [phi_sub, phi_fixed _ _ hJ, ← phi_sub] at h
      · have h := phi_psd (OmegaTilde mA mB) (h₂ t ht.le (min_le_right _ _))
        rwa [phi_sub, phi_fixed _ _ hJ', ← phi_sub] at h
    have he := hmin (H - D) hK (by simpa using hD)
    have hzero : t • vecMulVec v v = 0 := sub_eq_self.mp he
    simpa [ht.ne'] using hzero
  · intro h K hK hD
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [ext_iff_mulVec]
    intro v
    rw [zero_mulVec]
    have hv := Submodule.mem_inf.mpr
      ⟨range_of_sub hH.2.1 hD (phi_dominates hK.2.1 hD) v,
       range_of_sub hH.2.2 hD (phi_dominates hK.2.2 hD) v⟩
    rwa [h, Submodule.mem_bot] at hv
