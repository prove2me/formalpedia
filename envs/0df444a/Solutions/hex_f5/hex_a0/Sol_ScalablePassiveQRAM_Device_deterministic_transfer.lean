-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.deterministic_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:17:36.627572+00:00
-- url     : https://prove2.me/submissions/bc26d836-95cf-4500-87d2-e185e88744f9

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device

def pB (L k : ℕ) : ℂ := ((Real.sqrt (L.choose k : ℝ) : ℝ) : ℂ)
def pW (L : ℕ) (Ω : ℝ) (j : ℕ) : ℂ :=
  ((Ω / 2 * Real.sqrt (((j+1 : ℕ) : ℝ) * ((L-j : ℕ) : ℝ)) : ℝ) : ℂ)
def pC (Ω : ℝ) (z : ℂ) : ℂ := Complex.cos (Ω * z / 2)
def pS (Ω : ℝ) (z : ℂ) : ℂ := Complex.sin (Ω * z / 2)
def pPsi (L : ℕ) (Ω : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  pB L k * pC Ω z ^ (L - k) * (-Complex.I * pS Ω z) ^ k
def pHv (L : ℕ) (Ω : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  (if 0 < k then pW L Ω (k-1) * pPsi L Ω z (k-1) else 0) +
  (if k < L then pW L Ω k * pPsi L Ω z (k+1) else 0)

theorem choose_nat_A (L m : ℕ) (hm : m < L) :
    (m+1) * (L-m) * L.choose m = (m+1)^2 * L.choose (m+1) := by
  have h := Nat.choose_succ_right_eq L m
  calc (m+1) * (L-m) * L.choose m = (m+1) * (L.choose m * (L - m)) := by ring
    _ = (m+1) * (L.choose (m+1) * (m+1)) := by rw [h]
    _ = _ := by ring

theorem choose_nat_B (L m : ℕ) (hm : m < L) :
    (m+1) * (L-m) * L.choose (m+1) = (L-m)^2 * L.choose m := by
  have h := Nat.choose_succ_right_eq L m
  calc (m+1) * (L-m) * L.choose (m+1) = (L-m) * (L.choose (m+1) * (m+1)) := by ring
    _ = (L-m) * (L.choose m * (L - m)) := by rw [h]
    _ = _ := by ring

theorem sqrt_A (L m : ℕ) (hm : m < L) :
    Real.sqrt (((m+1 : ℕ) : ℝ) * ((L-m : ℕ) : ℝ)) * Real.sqrt (L.choose m : ℝ) =
      ((m+1 : ℕ) : ℝ) * Real.sqrt (L.choose (m+1) : ℝ) := by
  rw [← Real.sqrt_mul (by positivity)]
  have h := congrArg (Nat.cast (R := ℝ)) (choose_nat_A L m hm)
  push_cast at h
  rw [show ((m+1 : ℕ) : ℝ) = (m:ℝ)+1 by push_cast; ring, h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem sqrt_B (L m : ℕ) (hm : m < L) :
    Real.sqrt (((m+1 : ℕ) : ℝ) * ((L-m : ℕ) : ℝ)) * Real.sqrt (L.choose (m+1) : ℝ) =
      ((L-m : ℕ) : ℝ) * Real.sqrt (L.choose m : ℝ) := by
  rw [← Real.sqrt_mul (by positivity)]
  have h := congrArg (Nat.cast (R := ℝ)) (choose_nat_B L m hm)
  push_cast at h
  rw [show ((m+1 : ℕ) : ℝ) = (m:ℝ)+1 by push_cast; ring, h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

theorem pWB_A (L m : ℕ) (Ω : ℝ) (hm : m < L) :
    pW L Ω m * pB L m = (Ω:ℂ)/2 * ((m:ℂ)+1) * pB L (m+1) := by
  unfold pW pB
  rw [← Complex.ofReal_mul, mul_assoc, sqrt_A L m hm]
  push_cast; ring

theorem pWB_B (L m : ℕ) (Ω : ℝ) (hm : m < L) :
    pW L Ω m * pB L (m+1) = (Ω:ℂ)/2 * (((L-m : ℕ) : ℝ) : ℂ) * pB L m := by
  unfold pW pB
  rw [← Complex.ofReal_mul, mul_assoc, sqrt_B L m hm]
  push_cast; ring

theorem pPsi_hasDeriv_raw (L : ℕ) (Ω : ℝ) (z : ℂ) (k : ℕ) :
    HasDerivAt (fun w => pPsi L Ω w k)
      (pB L k * (((L - k : ℕ) : ℂ) * pC Ω z ^ (L - k - 1) * (-pS Ω z * ((Ω:ℂ)/2)) *
          (-Complex.I * pS Ω z) ^ k +
        pC Ω z ^ (L - k) * ((k : ℂ) * (-Complex.I * pS Ω z) ^ (k - 1) *
          (-Complex.I * (pC Ω z * ((Ω:ℂ)/2)))))) z := by
  have hθ : HasDerivAt (fun w : ℂ => (Ω:ℂ) * w / 2) ((Ω:ℂ)/2) z := by
    simpa using ((hasDerivAt_id z).const_mul (Ω:ℂ)).div_const 2
  have hc : HasDerivAt (fun w => pC Ω w) (-pS Ω z * ((Ω:ℂ)/2)) z :=
    (Complex.hasDerivAt_cos _).comp z hθ
  have hs : HasDerivAt (fun w => pS Ω w) (pC Ω z * ((Ω:ℂ)/2)) z :=
    (Complex.hasDerivAt_sin _).comp z hθ
  have h1 := (hc.pow (L - k))
  have h2 := ((hs.const_mul (-Complex.I)).pow k)
  have h3 := (h1.mul h2).const_mul (pB L k)
  have e : (fun w => pPsi L Ω w k) = (fun y => pB L k *
      ((fun w => pC Ω w) ^ (L - k) * (fun y => -Complex.I * pS Ω y) ^ k) y) := by
    funext w; simp only [pPsi, Pi.mul_apply, Pi.pow_apply, mul_assoc]
  rw [e]
  exact h3.congr_deriv (by simp only [Pi.pow_apply])

theorem pPsi_ode (L : ℕ) (Ω : ℝ) (z : ℂ) (k : ℕ) (hk : k ≤ L) :
    HasDerivAt (fun w => pPsi L Ω w k) (-Complex.I * pHv L Ω z k) z := by
  refine (pPsi_hasDeriv_raw L Ω z k).congr_deriv ?_
  set C := pC Ω z
  set S := pS Ω z
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- k = 0
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp [pHv]
    · obtain ⟨r, rfl⟩ : ∃ r, L = r + 1 := ⟨L - 1, by omega⟩
      have hB := pWB_B (r+1) 0 Ω (by omega)
      simp only [pHv, lt_irrefl, if_false, zero_add, hL, if_true, pPsi]
      simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, pow_one, mul_one, Nat.cast_zero,
        zero_mul, mul_zero, add_zero] at hB ⊢
      rw [show pW (r + 1) Ω 0 * (pB (r + 1) (0 + 1) * C ^ r * (-Complex.I * S)) =
        (pW (r + 1) Ω 0 * pB (r + 1) 1) * C ^ r * (-Complex.I * S) by ring, hB]
      push_cast
      linear_combination (-(pB (r+1) 0) * ((r:ℂ)+1) * C ^ r * S * ((Ω:ℂ)/2)) * Complex.I_sq
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hA := pWB_A L m Ω (by omega)
    rcases Nat.lt_or_ge (m+1) L with hlt | hge
    · obtain ⟨r, rfl⟩ : ∃ r, L = m + 1 + r + 1 := ⟨L - (m+2), by omega⟩
      have hB := pWB_B (m + 1 + r + 1) (m+1) Ω hlt
      have e1 : m + 1 + r + 1 - (m + 1) = r + 1 := by omega
      have e2 : m + 1 + r + 1 - (m + 1) - 1 = r := by omega
      have e3 : m + 1 + r + 1 - m = r + 2 := by omega
      have e4 : m + 1 + r + 1 - (m + 1 + 1) = r := by omega
      simp only [pHv, hk0, hlt, if_true, pPsi, Nat.add_sub_cancel, e1, e2, e3, e4] at hB ⊢
      rw [show pW (m + 1 + r + 1) Ω m * (pB (m + 1 + r + 1) m * C ^ (r + 2) * (-Complex.I * S) ^ m) =
          (pW (m + 1 + r + 1) Ω m * pB (m + 1 + r + 1) m) * C ^ (r + 2) * (-Complex.I * S) ^ m by ring,
        show pW (m + 1 + r + 1) Ω (m+1) * (pB (m + 1 + r + 1) (m + 1 + 1) * C ^ r *
            (-Complex.I * S) ^ (m + 1 + 1)) =
          (pW (m + 1 + r + 1) Ω (m+1) * pB (m + 1 + r + 1) (m + 1 + 1)) * C ^ r *
            (-Complex.I * S) ^ (m + 1 + 1) by ring, hA, hB]
      push_cast
      linear_combination (-(pB (m+1+r+1) (m+1)) * ((r:ℂ)+1) * C ^ r * S * ((Ω:ℂ)/2) *
        (-Complex.I * S) ^ (m+1)) * Complex.I_sq
    · have hL : L = m + 1 := by omega
      subst hL
      simp only [pHv, hk0, lt_irrefl, if_true, if_false, add_zero, pPsi, Nat.add_sub_cancel,
        Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
      rw [show m + 1 - m = 1 by omega, pow_one]
      rw [show pW (m + 1) Ω m * (pB (m + 1) m * C * (-Complex.I * S) ^ m) =
          (pW (m + 1) Ω m * pB (m + 1) m) * C * (-Complex.I * S) ^ m by ring, hA]
      push_cast
      ring

theorem okm {a : Type} [Fintype a] [DecidableEq a] (p q : a) (v : a → ℂ) :
    outer (ket p) (ket q) *ᵥ v = v q • ket p := by
  funext i
  simp only [Matrix.mulVec, dotProduct, outer, ket, Pi.smul_apply, smul_eq_mul]
  simp [Finset.sum_ite_eq', mul_comm]

def vN (L : ℕ) (v : Fin (L+1) → ℂ) (j : ℕ) : ℂ := if h : j < L + 1 then v ⟨j, h⟩ else 0

theorem path_mulVec (L : ℕ) (Ω : ℝ) (v : Fin (L+1) → ℂ) (k : Fin (L+1)) :
    (pathHamiltonian L Ω *ᵥ v) k =
      (if 0 < k.val then pW L Ω (k.val-1) * vN L v (k.val-1) else 0) +
      (if k.val < L then pW L Ω k.val * vN L v (k.val+1) else 0) := by
  unfold pathHamiltonian
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, okm, Finset.sum_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ j : Fin L, ((Ω / 2 * Real.sqrt (((j.val+1 : ℕ) : ℝ) * ((L-j.val : ℕ) : ℝ)) : ℝ) : ℂ) *
      (v ⟨j.val, by omega⟩ * ket (⟨j.val+1, by omega⟩ : Fin (L+1)) k) =
      (fun i : ℕ => if k.val = i + 1 then pW L Ω i * vN L v i else 0) j.val := by
    intro j
    simp only [ket, Fin.ext_iff, vN, show j.val < L + 1 by omega, dif_pos, pW]
    split_ifs <;> simp
  have h2 : ∀ j : Fin L, ((Ω / 2 * Real.sqrt (((j.val+1 : ℕ) : ℝ) * ((L-j.val : ℕ) : ℝ)) : ℝ) : ℂ) *
      (v ⟨j.val+1, by omega⟩ * ket (⟨j.val, by omega⟩ : Fin (L+1)) k) =
      (fun i : ℕ => if k.val = i then pW L Ω i * vN L v (i+1) else 0) j.val := by
    intro j
    simp only [ket, Fin.ext_iff, vN, show j.val + 1 < L + 1 by omega, dif_pos, pW]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_congr rfl (fun j _ => h2 j),
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if k.val = i + 1 then pW L Ω i * vN L v i else 0) L,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if k.val = i then pW L Ω i * vN L v (i+1) else 0) L]
  congr 1
  · split_ifs with hk
    · rw [Finset.sum_eq_single (k.val - 1)]
      · rw [if_pos (by omega)]
      · intro b _ hb; simp only [ite_eq_right_iff]; intro h; omega
      · intro hn; simp at hn; omega
    · apply Finset.sum_eq_zero; intro b _; simp only [ite_eq_right_iff]; intro h; omega
  · split_ifs with hk
    · rw [Finset.sum_eq_single k.val]
      · simp
      · intro b _ hb; simp only [ite_eq_right_iff]; intro h; omega
      · intro hn; simp at hn; omega
    · apply Finset.sum_eq_zero; intro b hb; simp only [ite_eq_right_iff]; intro h
      simp at hb; omega

def psiV (L : ℕ) (Ω : ℝ) (z : ℂ) : Fin (L+1) → ℂ := fun k => pPsi L Ω z k.val

theorem psiV_ode (L : ℕ) (Ω : ℝ) (z : ℂ) :
    HasDerivAt (psiV L Ω) (-Complex.I • (pathHamiltonian L Ω *ᵥ psiV L Ω z)) z := by
  rw [hasDerivAt_pi]
  intro k
  have h := pPsi_ode L Ω z k.val (by omega)
  have e : (-Complex.I • (pathHamiltonian L Ω *ᵥ psiV L Ω z)) k = -Complex.I * pHv L Ω z k.val := by
    rw [Pi.smul_apply, smul_eq_mul, path_mulVec]
    congr 1
    unfold pHv vN psiV
    congr 1
    · split_ifs with h1 <;> first | rfl | (exfalso; omega)
    · split_ifs with h1 <;> first | rfl | (exfalso; omega)
  rw [e]; exact h

set_option backward.isDefEq.respectTransparency false in
theorem toE_expz_deriv {a : Type} [Fintype a] [DecidableEq a] (K : Matrix a a ℂ) (u : ℂ) :
    HasDerivAt (fun v : ℂ => Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (v • K)))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (u • K) * K)) u := by
  open scoped Matrix.Norms.Operator in
  have h := hasDerivAt_exp_smul_const K u
  open scoped Matrix.Norms.Operator in
  let L : Matrix a a ℂ →L[ℂ] (EuclideanSpace ℂ a →L[ℂ] EuclideanSpace ℂ a) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := a)).toAlgEquiv.toLinearMap
  open scoped Matrix.Norms.Operator in
  exact L.hasFDerivAt.comp_hasDerivAt u h

theorem mexp_neg_mul {a : Type} [Fintype a] [DecidableEq a] (X : Matrix a a ℂ) :
    NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel,
    NormedSpace.exp_zero]

theorem psiV_eq_exp (L : ℕ) (Ω : ℝ) [DecidableEq (Fin (L+1))] (z : ℂ) :
    psiV L Ω z = NormedSpace.exp ((-z) • (Complex.I • pathHamiltonian L Ω)) *ᵥ psiV L Ω 0 := by
  set H := pathHamiltonian L Ω
  set K : Matrix (Fin (L+1)) (Fin (L+1)) ℂ := Complex.I • H
  let c : ℂ → (EuclideanSpace ℂ (Fin (L+1)) →L[ℂ] EuclideanSpace ℂ (Fin (L+1))) :=
    fun v => Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (v • K))
  let u : ℂ → EuclideanSpace ℂ (Fin (L+1)) := fun v => WithLp.toLp 2 (psiV L Ω v)
  have hu : ∀ z, HasDerivAt u (WithLp.toLp 2 (-Complex.I • (H *ᵥ psiV L Ω z))) z := by
    intro z
    exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (L+1) => ℂ)).symm.hasFDerivAt.comp_hasDerivAt
      z (psiV_ode L Ω z)
  have hΦ : ∀ z, HasDerivAt (fun v => c v (u v)) 0 z := by
    intro z
    have h := (toE_expz_deriv K z).clm_apply (hu z)
    refine h.congr_deriv ?_
    rw [map_mul, ContinuousLinearMap.mul_apply, ← map_add]
    have : Matrix.toEuclideanCLM (𝕜 := ℂ) K (u z) + WithLp.toLp 2 (-Complex.I • (H *ᵥ psiV L Ω z)) = 0 := by
      simp only [u, Matrix.toEuclideanCLM_toLp, K, Matrix.smul_mulVec, ← WithLp.toLp_add, neg_smul,
        add_neg_cancel]
      rfl
    rw [this, map_zero]
  have hconst := is_const_of_deriv_eq_zero (f := fun v => c v (u v))
    (fun z => (hΦ z).differentiableAt) (fun z => (hΦ z).deriv) z 0
  have h0 : c 0 = 1 := by simp [c]
  simp only [h0, ContinuousLinearMap.one_apply] at hconst
  have key : u z = Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((-z) • K)) (u 0) := by
    rw [← hconst]
    simp only [c]
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, neg_smul, mexp_neg_mul, map_one,
      ContinuousLinearMap.one_apply]
  have := congrArg (WithLp.ofLp) key
  simpa [u] using this

theorem psiV_zero (L : ℕ) (Ω : ℝ) {inst : DecidableEq (Fin (L+1))} :
    psiV L Ω 0 = @ket _ inst (⟨0, by omega⟩ : Fin (L+1)) := by
  funext k
  simp only [psiV, pPsi, pC, pS, ket, mul_zero, zero_div, Complex.cos_zero, Complex.sin_zero,
    one_pow, mul_one]
  by_cases hk : k = ⟨0, by omega⟩
  · subst hk; simp [pB]
  · have : k.val ≠ 0 := fun h => hk (Fin.ext h)
    rw [if_neg hk, zero_pow this, mul_zero]

theorem psiV_end (L : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) {inst : DecidableEq (Fin (L+1))} :
    psiV L Ω ((Real.pi / Ω : ℝ) : ℂ) =
      Complex.exp (Complex.I * (phase L : ℂ)) • @ket _ inst (⟨L, by omega⟩ : Fin (L+1)) := by
  have hθ : (Ω:ℂ) * ((Real.pi / Ω : ℝ) : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) := by
    have : (Ω:ℂ) ≠ 0 := by exact_mod_cast hΩ.ne'
    push_cast; field_simp
  have hc : pC Ω ((Real.pi / Ω : ℝ) : ℂ) = 0 := by
    rw [pC, hθ, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  have hs : pS Ω ((Real.pi / Ω : ℝ) : ℂ) = 1 := by
    rw [pS, hθ, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
  have hph : Complex.exp (Complex.I * (phase L : ℂ)) = (-Complex.I) ^ L := by
    have e : Complex.I * (phase L : ℂ) = (L : ℂ) * (((-(Real.pi/2)) : ℝ) * Complex.I) := by
      unfold phase; push_cast; ring
    rw [e, Complex.exp_nat_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  funext k
  simp only [psiV, pPsi, hc, hs, mul_one, Pi.smul_apply, ket, smul_eq_mul, hph]
  by_cases hk : k = ⟨L, by omega⟩
  · subst hk; simp [pB]
  · have : L - k.val ≠ 0 := by
      have := k.isLt
      intro h; apply hk; ext; simp; omega
    rw [if_neg hk, zero_pow this, mul_zero, zero_mul, mul_zero]

theorem pst_main (L : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) [inst : DecidableEq (Fin (L+1))] :
    @evolve _ _ inst (pathHamiltonian L Ω) (Real.pi / Ω) *ᵥ @ket _ inst (⟨0,by omega⟩ : Fin (L+1)) =
      Complex.exp (Complex.I * (phase L : ℂ)) • @ket _ inst (⟨L,by omega⟩ : Fin (L+1)) := by
  rw [← psiV_zero L Ω, ← psiV_end L Ω hΩ, psiV_eq_exp L Ω ((Real.pi / Ω : ℝ) : ℂ)]
  unfold evolve
  rw [smul_smul]

end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

section
local instance mexpPstDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance mexpPstDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (L : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) :
    evolve (pathHamiltonian L Ω) (Real.pi / Ω) *ᵥ ket (⟨0,by omega⟩ : Fin (L+1)) =
      Complex.exp (Complex.I * (phase L : ℂ)) • ket (⟨L,by omega⟩ : Fin (L+1)) :=
  pst_main L Ω hΩ
end
