-- Prove2me | solution 1 for OAI.PiExponent.LogarithmicJetIdeals.raw_packet_zero_implies_weighted_formalJet_coeff_zero
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T09:32:28.030135+00:00
-- url     : https://prove2.me/submissions/e8388d7c-7688-4858-a6ce-5a1befe14aca

import Definitions.hex_76.hex_46.Def_OAI_PiExponent_AdmissibleFormalInterpolation
import Definitions.hex_44.hex_2e.Def_OAI_PiExponent_LogarithmicJetIdeals

open OAI.PiExponent
open OAI.PiExponent.AdmissibleFormalInterpolation
open OAI.PiExponent.LogarithmicJetIdeals

namespace P2M_f8fbadb2

/-- On `m = 0`, the formal jet of `X 0 - 1` is the power series variable `X 0`. -/
lemma formalJet_X_sub_one (c : Fin 0 → ℂ) :
    AdmissibleFormalInterpolation.formalJet c
      (MvPolynomial.X 0 - 1 : MvPolynomial (Fin (0 + 1)) ℂ) = MvPowerSeries.X 0 := by
  simp [AdmissibleFormalInterpolation.formalJet]

lemma exponentVector_one :
    InterpolationMatrix.exponentVector (fun _ : Fin 1 => 1) = Finsupp.single 0 1 := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp [InterpolationMatrix.exponentVector]

lemma exponentVector_zero :
    InterpolationMatrix.exponentVector (fun _ : Fin 1 => 0) = 0 := by
  refine Finsupp.ext fun i => ?_
  fin_cases i
  simp [InterpolationMatrix.exponentVector]

end P2M_f8fbadb2

open P2M_f8fbadb2 in
theorem solution : ¬ (∀ {m : ℕ} (K : ℕ) (v0 theta : ℝ) (w : Fin m → ℝ) (H : ℝ)
    (r : Fin m → ℂ) (P : MvPolynomial (Fin (m + 1)) ℂ)
    (_hpacket : rawPacketMap K v0 theta w H r P = 0)
    (j : Fin K) (a : Fin (m + 1) → ℕ)
    (_ha : (∑ i, InterpolationMatrix.rowWeights v0 theta w i * (a i : ℝ)) < H),
    MvPowerSeries.coeff (InterpolationMatrix.exponentVector a)
      (AdmissibleFormalInterpolation.formalJet
        (fun i => (j.val : ℂ) * r i) P) = 0) := by
  intro h
  have key := @h 0 1 0 0 Fin.elim0 1 Fin.elim0 (MvPolynomial.X 0 - 1) ?_ 0 (fun _ => 1) ?_
  · rw [formalJet_X_sub_one, exponentVector_one] at key
    simp [MvPowerSeries.coeff_X] at key
  · funext rho
    obtain ⟨jj, ⟨b, hb⟩⟩ := rho
    have hb0 : b 0 = 0 := by
      simp [strictWeightedSimplex, realWeightedSimplex,
        Fintype.mem_piFinset, InterpolationMatrix.rowWeights] at hb
      omega
    have hbz : b = fun _ => 0 := by
      funext i
      fin_cases i
      simpa using hb0
    subst hbz
    simp only [rawPacketMap, Pi.zero_apply]
    rw [formalJet_X_sub_one, exponentVector_zero]
    rw [MvPowerSeries.coeff_X, if_neg]
    exact (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  · simp [InterpolationMatrix.rowWeights]

