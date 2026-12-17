-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.ideal_spectral_error
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:54:57.000503+00:00
-- url     : https://prove2.me/submissions/77a0aad7-cb73-462c-b7f5-4557570a5061
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_44.hex_35.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_erasure_survival_bound
import Theorems.hex_19.hex_8c.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_ideal_erasure_transfer
open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P67
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator
set_option maxHeartbeats 800000

private lemma stopping_bound (x l e : ℝ) (T : ℕ) (hx : 1 ≤ x)
    (hl : 0 ≤ l) (hg : l < 1) (he : 0 < e)
    (ht : Real.log (2 * e⁻¹ ^ 2 * x) / (1-l) ≤ T) :
    2 * (Real.sqrt x * l ^ T) ≤ e ^ 2 := by
  have hx' : 0 < x := by linarith
  have hroot : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_iff]
    exact ⟨hx'.le, by nlinarith⟩
  have hb : l ^ T ≤ (2 * e⁻¹ ^ 2 * x)⁻¹ := by
    calc
      l ^ T ≤ Real.exp (l-1) ^ T := by
        exact pow_le_pow_left₀ hl (by linarith [Real.add_one_le_exp (l-1)]) T
      _ = Real.exp (T * (l-1)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-Real.log (2 * e⁻¹ ^ 2 * x)) := by
        apply Real.exp_le_exp.mpr
        linarith [(div_le_iff₀ (sub_pos.mpr hg)).mp ht]
      _ = _ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
  calc
    _ ≤ 2 * (x * (2 * e⁻¹ ^ 2 * x)⁻¹) := by gcongr
    _ = _ := by field_simp

theorem solution {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (phi : K → EuclideanSpace ℂ I) (a : K)
    (hK : 2 ≤ Fintype.card K) (hphi : ∀ k, IsState (phi k))
    (hgen : Generates (pureSamples phi)) :
    0 ≤ lambdaPerp phi a ∧ lambdaPerp phi a < 1 ∧
    (∀ (U : Matrix.unitaryGroup I ℂ) (rho : Matrix I I ℂ), IsDensityMatrix rho →
      InSampleSupport (pureSamples phi) rho → ∀ T : ℕ, 1 ≤ T →
      1 - Real.sqrt (sampleDimension (pureSamples phi) - 1 : ℝ) * lambdaPerp phi a ^ T ≤
        rootFidelity (emulate phi a (U : Matrix I I ℂ) T rho) (densityConjugation (U : Matrix I I ℂ) rho)) ∧
    (∀ (U : Matrix.unitaryGroup I ℂ) (rho : Matrix I I ℂ), IsDensityMatrix rho →
      InSampleSupport (pureSamples phi) rho → ∀ eps : ℝ, 0 < eps → eps < 1 →
      2 ≤ sampleDimension (pureSamples phi) → ∀ T : ℕ, 1 ≤ T →
      Real.log (2 * eps⁻¹ ^ 2 * (sampleDimension (pureSamples phi) - 1 : ℝ)) /
        (1 - lambdaPerp phi a) ≤ T →
      traceDistance (emulate phi a (U : Matrix I I ℂ) T rho) (densityConjugation (U : Matrix I I ℂ) rho) ≤ eps) ∧
    (sampleDimension (pureSamples phi) = 1 →
      ∀ (U : Matrix.unitaryGroup I ℂ) (rho : Matrix I I ℂ), IsDensityMatrix rho →
        InSampleSupport (pureSamples phi) rho → emulate phi a (U : Matrix I I ℂ) 0 rho = densityConjugation (U : Matrix I I ℂ) rho) := by
  have hl : 0 ≤ lambdaPerp phi a := by
    unfold lambdaPerp specNorm
    exact norm_nonneg _
  obtain ⟨hg, hs⟩ := erasure_survival_bound phi a hK hphi hgen
  have hf := ideal_erasure_transfer phi a hK hphi
  refine ⟨hl, hg, ?_, ?_, ?_⟩
  · intro U rho hr hin T _
    exact (sub_le_comm.mp (hs rho hr hin T)).trans (hf U rho hr T).1
  · intro U rho hr hin eps he _ hd T _ ht
    refine (hf U rho hr T).2.1.trans (Real.sqrt_le_iff.mpr ⟨he.le, ?_⟩)
    have hd' : (2:ℝ) ≤ sampleDimension (pureSamples phi) := by exact_mod_cast hd
    exact (mul_le_mul_of_nonneg_left (hs rho hr hin T) (by norm_num : (0:ℝ) ≤ 2)).trans
      (stopping_bound _ _ _ T (by linarith) hl hg he ht)
  · intro hd U rho hr hin
    apply (hf U rho hr 0).2.2
    have hb := hs rho hr hin 0
    simpa [hd] using hb
