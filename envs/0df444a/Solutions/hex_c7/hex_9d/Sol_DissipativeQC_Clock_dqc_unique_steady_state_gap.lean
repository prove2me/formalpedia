-- Prove2me | solution 1 for DissipativeQC.Clock.dqc_unique_steady_state_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T10:37:18.330489+00:00
-- url     : https://prove2.me/submissions/7fb79337-4e2c-404a-ba0a-dc60e69dd1b6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_42.hex_24.Thm_DissipativeQC_Clock_steady_state
import Theorems.hex_51.hex_1d.Thm_DissipativeQC_Clock_gate_removal
import Theorems.hex_85.hex_af.Thm_DissipativeQC_Clock_unique_fixed_point
import Theorems.hex_26.hex_23.Thm_DissipativeQC_Clock_identity_gap

noncomputable section
open scoped Matrix Kronecker ComplexConjugate ComplexOrder

namespace DqcAssembly

open DissipativeQC.Clock Matrix

variable {N T : ℕ}

theorem kron_single_mul (A B : Matrix (Qubits N) (Qubits N) ℂ) (a b c d : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ)) * (B ⊗ₖ single c d (1 : ℂ)) =
      if b = c then (A * B) ⊗ₖ single a d (1 : ℂ) else 0 := by
  rw [← Matrix.mul_kronecker_mul]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, one_mul]
  · rw [single_mul_single_of_ne (h := h), Matrix.kronecker_zero]

theorem conjTranspose_kron_single (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    (A ⊗ₖ single a b (1 : ℂ))ᴴ = Aᴴ ⊗ₖ single b a (1 : ℂ) := by
  rw [Matrix.conjTranspose_kronecker]
  congr 1
  ext i j
  by_cases h1 : b = i <;> by_cases h2 : a = j <;> simp [Matrix.single, h1, h2]

theorem W_conj (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (A : Matrix (Qubits N) (Qubits N) ℂ) (a b : Fin (T + 1)) :
    gateRemoval U * (A ⊗ₖ single a b (1 : ℂ)) * (gateRemoval U)ᴴ =
      (gatePrefix U a * A * (gatePrefix U b)ᴴ) ⊗ₖ single a b (1 : ℂ) := by
  have hWh : (gateRemoval U)ᴴ = ∑ t, (gatePrefix U t)ᴴ ⊗ₖ single t t (1 : ℂ) := by
    rw [gateRemoval, Matrix.conjTranspose_sum]
    simp only [conjTranspose_kron_single]
  rw [hWh, gateRemoval, Matrix.sum_mul, Matrix.sum_mul, Finset.sum_eq_single a]
  · rw [kron_single_mul, if_pos rfl, Matrix.mul_sum, Finset.sum_eq_single b]
    · rw [kron_single_mul, if_pos rfl]
    · intro t _ ht
      rw [kron_single_mul, if_neg (Ne.symm ht)]
    · simp
  · intro s _ hs
    rw [kron_single_mul, if_neg hs, Matrix.zero_mul]
  · simp

theorem gatePrefix_one (t : Fin (T + 1)) :
    gatePrefix (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ)) t = 1 := by
  simp [gatePrefix]

/-- Conjugating the identity-circuit history state by `W` gives the history state of `U`. -/
theorem W_rho0 (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ) :
    gateRemoval U * rho0 (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ)) *
      (gateRemoval U)ᴴ = rho0 U := by
  rw [rho0, rho0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [W_conj]
  congr 1
  simp only [histVec, gatePrefix_one, Matrix.one_mulVec, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.star_mulVec]

end DqcAssembly

open DissipativeQC.Clock DqcAssembly Matrix

theorem solution (N T : ℕ) (hT : 2 ≤ T)
    (U : Fin T → Matrix (Qubits N) (Qubits N) ℂ)
    (hU : ∀ t, U t ∈ Matrix.unitaryGroup (Qubits N) ℂ) :
    (dqcGen U (rho0 U) = 0 ∧ (rho0 U).PosSemidef ∧ (rho0 U).trace = 1) ∧
    (∀ X : Matrix (Sys N T) (Sys N T) ℂ,
      dqcGen U X = 0 → ∃ c : ℂ, X = c • rho0 U) ∧
    (5 ≤ T → ∀ μ : ℂ, (dqcGen U).HasEigenvalue μ → μ ≠ 0 →
      μ.re < -1 / (T : ℝ) ^ 2) := by
  obtain ⟨hWu, hcov, heig⟩ := gate_removal N T U hU
  set W := gateRemoval U with hWdef
  have hWWh : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWu
  have hWhW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hWu
  have hWZ : ∀ Z : Matrix (Sys N T) (Sys N T) ℂ, Wᴴ * (W * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hWhW, Matrix.one_mul]
  refine ⟨steady_state N T U hU, fun X hX => ?_, fun hT5 μ hμ hμ0 => ?_⟩
  · set X' := Wᴴ * X * W with hX'
    have hXX : W * X' * Wᴴ = X := by
      rw [hX', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWWh, Matrix.one_mul, Matrix.mul_assoc,
        hWWh, Matrix.mul_one]
    have h1 := hcov X'
    rw [hXX, hX] at h1
    have h2 : dqcGen (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ)) X' = 0 := by
      calc dqcGen (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ)) X'
          = Wᴴ * (W * dqcGen (fun _ : Fin T => (1 : Matrix (Qubits N) (Qubits N) ℂ)) X' * Wᴴ) * W := by
            simp only [Matrix.mul_assoc, hWZ, hWhW, Matrix.mul_one]
        _ = 0 := by rw [← h1, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨c, hc⟩ := unique_fixed_point N T hT X' h2
    refine ⟨c, ?_⟩
    rw [← hXX, hc, Matrix.mul_smul, Matrix.smul_mul, hWdef, W_rho0]
  · exact identity_gap N T hT5 μ ((heig μ).mp hμ) hμ0
