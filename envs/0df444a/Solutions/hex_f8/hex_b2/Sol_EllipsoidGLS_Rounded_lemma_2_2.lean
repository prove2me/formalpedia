-- Prove2me | solution 1 for EllipsoidGLS.Rounded.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:20:10.932775+00:00
-- url     : https://prove2.me/submissions/9df060c5-dcaa-47d9-b54b-1946b7d8563a

import Mathlib
import Definitions.hex_a5.hex_93.Def_LinearOptimization_Ellipsoid
import Definitions.hex_6e.hex_ae.Def_EllipsoidGLS_Rounded_Basic
import Definitions.hex_7d.hex_cd.Def_EllipsoidGLS_Rounded_Run
import Theorems.hex_27.hex_cc.Thm_EllipsoidGLS_Rounded_lemma_2_1
import Theorems.hex_8c.hex_d7.Thm_EllipsoidGLS_Rounded_vol_step
import Theorems.hex_ad.hex_61.Thm_EllipsoidGLS_Rounded_mem_ellipsoid_iff_forall
import Theorems.hex_d4.hex_f2.Thm_EllipsoidGLS_Rounded_volume_ellipsoidBall

open Matrix EllipsoidGLS.Rounded

namespace L22Aux

lemma inv_smul_one {n : ℕ} (ρ : ℝ) (hρ : ρ ≠ 0) :
    (ρ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = (ρ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hρ), one_smul]

lemma mem_ball_iff {n : ℕ} (z x : Fin n → ℝ) (ρ : ℝ) (hρ : 0 < ρ) :
    x ∈ LinearOptimization.ellipsoidBall z ρ ↔ (x - z) ⬝ᵥ (x - z) ≤ ρ ^ 2 := by
  unfold LinearOptimization.ellipsoidBall LinearOptimization.ellipsoid
  rw [inv_smul_one ρ hρ.ne', Set.mem_setOf_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  have h2 : 0 < ρ ^ 2 := by positivity
  rw [inv_mul_le_iff₀ h2, mul_one]

lemma cs_sq {n : ℕ} (c w : Fin n → ℝ) : (c ⬝ᵥ w) ^ 2 ≤ (c ⬝ᵥ c) * (w ⬝ᵥ w) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c w
  unfold dotProduct
  simpa [sq] using this

lemma dot_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))

end L22Aux

open L22Aux in
theorem solution
    {n : ℕ} (hn : 2 ≤ n) (K : Set (Fin n → ℝ)) (a₀ c : Fin n → ℝ) (r R ε : ℝ)
    (hK : IsConvexBody K a₀ r R) (hc : 1 ≤ euclNorm c) (hε : 0 < ε) (hεr : ε < r)
    (hR : 1 ≤ R)
    (N : ℕ) (hN : N = itN n R r ε c)
    (x : ℕ → Fin n → ℝ) (A : ℕ → Matrix (Fin n) (Fin n) ℝ) (feas : ℕ → Prop)
    (a d : ℕ → Fin n → ℝ)
    (hrun : IsRoundedRun K c a₀ R (itDelta n N R) (itP N) N x A feas a d) :
    ∀ k < N,
      MeasureTheory.volume (LinearOptimization.ellipsoid (x (k + 1)) (A (k + 1))) <
        ENNReal.ofReal (Real.exp (-1 / (5 * (n : ℝ)))) *
          MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := by
  intro k hk
  have hstep := vol_step hn K a₀ c r R ε hK hc hε hεr hR N hN x A feas a d hrun
  have h21 := lemma_2_1 hn K a₀ c r R ε hK hc hε hεr hR N hN x A feas a d hrun
  have hRpos : 0 < R := by linarith
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- finiteness of vol E_k
  have key : ∀ k ≤ N, MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * (n : ℝ)))) *
        MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := hstep k (by omega)
      have h2 := ih (by omega)
      calc _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
            MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := h1
        _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
            (ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * (n : ℝ)))) *
              MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0))) := by
            gcongr
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 3
            push_cast
            ring
  have hE0 : MeasureTheory.volume (LinearOptimization.ellipsoid (x 0) (A 0)) < ⊤ := by
    obtain ⟨h0x, h0A, -⟩ := hrun
    have hE : LinearOptimization.ellipsoid (x 0) (A 0) = LinearOptimization.ellipsoidBall a₀ R := by
      rw [h0x, h0A]; rfl
    rw [hE, (volume_ellipsoidBall hn1 a₀ R hRpos).2]
    exact ENNReal.ofReal_lt_top
  have hfin : MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) ≠ ⊤ :=
    ((key k hk.le).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE0)).ne
  -- positivity of vol E_k: it contains a Euclidean ball
  obtain ⟨hPD, -, -, hlow⟩ := h21 k hk.le
  set m : ℝ := R ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) with hm
  have hmpos : 0 < m := by positivity
  have hball : LinearOptimization.ellipsoidBall (x k) (Real.sqrt m) ⊆
      LinearOptimization.ellipsoid (x k) (A k) := by
    intro z hz
    rw [mem_ball_iff _ _ _ (Real.sqrt_pos.mpr hmpos), Real.sq_sqrt hmpos.le] at hz
    rw [mem_ellipsoid_iff_forall (A k) hPD]
    intro v
    calc (v ⬝ᵥ (z - x k)) ^ 2 ≤ (v ⬝ᵥ v) * ((z - x k) ⬝ᵥ (z - x k)) := cs_sq _ _
      _ ≤ (v ⬝ᵥ v) * m := mul_le_mul_of_nonneg_left hz (dot_self_nonneg v)
      _ = m * (v ⬝ᵥ v) := by ring
      _ ≤ _ := hlow v
  have hpos : MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) ≠ 0 := by
    obtain ⟨hV, hVb⟩ := volume_ellipsoidBall hn1 (x k) (Real.sqrt m) (Real.sqrt_pos.mpr hmpos)
    have : (0 : ENNReal) < MeasureTheory.volume (LinearOptimization.ellipsoidBall (x k) (Real.sqrt m)) := by
      rw [hVb, ENNReal.ofReal_pos]
      have := Real.sqrt_pos.mpr hmpos
      positivity
    exact (this.trans_le (MeasureTheory.measure_mono hball)).ne'
  calc _ ≤ ENNReal.ofReal (Real.exp (-1 / (4 * (n : ℝ)))) *
        MeasureTheory.volume (LinearOptimization.ellipsoid (x k) (A k)) := hstep k hk
    _ < _ := by
      rw [ENNReal.mul_lt_mul_iff_left hpos hfin]
      rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
      apply Real.exp_lt_exp.mpr
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
