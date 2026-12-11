-- Prove2me | solution 1 for SpecBeyondKW.corollary_4_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:10:58.128391+00:00
-- url     : https://prove2.me/submissions/fb041f39-c865-45d4-86b4-c678eed3c959
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8

noncomputable section

open Matrix MeasureTheory SpecBeyondKW MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

private theorem mixEst_isHermitian {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) :
    (mixEst n v).IsHermitian := by
  have hp : (pure v).IsHermitian := IsHermitian.ext fun i j => by
    simp [MixedCloning.Optimal.pure, mul_comm]
  have hGPS : (gpsEst n v).IsHermitian := by
    unfold gpsEst
    exact (hp.smul (by simp [IsSelfAdjoint])).sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  refine IsHermitian.ext fun i j => ?_
  change star (∑ z : Fin r, gpsEst n v (j, z) (i, z)) = _
  rw [star_sum]
  exact Finset.sum_congr rfl fun z _ => hGPS.apply (i, z) (j, z)

private theorem normSq_dot {d : ℕ} (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem expect_real_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (s : ℝ) (x : Fin d → ℂ) : expect A ((s : ℂ) • x) = s ^ 2 * expect A x := by
  unfold expect
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, mulVec_smul, smul_dotProduct,
    dotProduct_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem spec_le_of_relErr {d n : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : RelErr 432 n A B) (i : Fin d) :
    spec B i ≤ spec A i + 432 * Real.sqrt ((d / n : ℝ) * (spec A i + d / n)) := by
  let j := Fin.cast (Fintype.card_fin d).symm i
  obtain ⟨V, hV, hB_lower⟩ :=
    (QuantumOnePCA369.PauliPCA.hermitian_courant_fischer B hB j).2
  obtain ⟨x, hxV, hx0, hxA⟩ :=
    (QuantumOnePCA369.PauliPCA.hermitian_courant_fischer A hA j).1 V hV.ge
  let q : ℝ := ∑ k, ‖x k‖ ^ 2
  have hq : 0 < q := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hk)⟩
  have hscale : (Real.sqrt q)⁻¹ ^ 2 * q = 1 := by
    rw [inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  let w := ((↑((Real.sqrt q)⁻¹) : ℂ)) • x
  have hw : IsUnitVec w := by
    rw [IsUnitVec, ← normSq_dot]
    have hunit : (star w ⬝ᵥ w).re = expect 1 w := by simp [expect]
    rw [hunit, expect_real_smul]
    simpa [expect, normSq_dot, q] using hscale
  have hqa : expect A x ≤ spec A i * q := by
    simpa [expect, spec, hA, j, normSq_dot, q] using hxA
  have hqb : spec B i * q ≤ expect B x := by
    simpa [expect, spec, hB, j, normSq_dot, q] using hB_lower x hxV
  have ha : expect A w ≤ spec A i := by
    rw [expect_real_smul]
    calc
      _ ≤ (Real.sqrt q)⁻¹ ^ 2 * (spec A i * q) := mul_le_mul_of_nonneg_left hqa (sq_nonneg _)
      _ = _ := by rw [mul_left_comm, hscale, mul_one]
  have hb : spec B i ≤ expect B w := by
    rw [expect_real_smul]
    calc
      _ = (Real.sqrt q)⁻¹ ^ 2 * (spec B i * q) := by rw [mul_left_comm, hscale, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hqb (sq_nonneg _)
  have herr := (le_abs_self _).trans (h w hw)
  simp only [expect, sub_mulVec, dotProduct_sub, Complex.sub_re] at herr
  change expect B w - expect A w ≤
    432 * Real.sqrt ((d / n : ℝ) * (expect A w + d / n)) at herr
  have hs : Real.sqrt ((d / n : ℝ) * (expect A w + d / n)) ≤
      Real.sqrt ((d / n : ℝ) * (spec A i + d / n)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add_left ha _) (by positivity))
  linarith only [ha, hb, herr, hs]

theorem solution (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) :
    mixJoint d r n ψ₀ {p | ∀ i : Fin d,
      spec (mixEst n p.2) i ≤ spec ρ i + 432 * Real.sqrt ((d / n : ℝ) * (spec ρ i + d / n))} ≥
      ENNReal.ofReal 0.99 := by
  refine (SpecBeyondKW.theorem_4_8 d r n hn hrd ρ hρ ψ₀ hψ₀).trans (measure_mono ?_)
  intro p hp i
  exact spec_le_of_relErr hρ.1.isHermitian (mixEst_isHermitian n p.2) hp i
