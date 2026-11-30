-- Prove2me | solution 1 for GlobalTheory.TaylorSubst.X_pow_dvd_subst_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:23:51.716901+00:00
-- url     : https://prove2.me/submissions/c3942f6a-01a7-4475-a818-59683cc60055

import Mathlib
import Definitions.hex_c8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesTaylorSubstFirstOrder
import Theorems.hex_16.hex_cb.Thm_GlobalTheory_TaylorSubst_X_pow_dvd_sub_trunc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.TaylorSubst
variable {k : Type} [Field k]
namespace GlobalTheory.TaylorSubst
theorem _root_.solution (χ u v : PowerSeries k) (n : ℕ)
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0)
    (huv : (PowerSeries.X : PowerSeries k) ^ n ∣ u - v) :
    (PowerSeries.X : PowerSeries k) ^ n ∣
      (χ.subst u : PowerSeries k) - (χ.subst v : PowerSeries k) := by
  have hsu := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have hsv := PowerSeries.HasSubst.of_constantCoeff_zero' hv
  obtain ⟨ρ, hρ⟩ := X_pow_dvd_sub_trunc χ n
  have hχ : χ = (PowerSeries.trunc n χ : PowerSeries k) + PowerSeries.X ^ n * ρ := by
    rw [← hρ]; ring
  rw [hχ, PowerSeries.subst_add hsu, PowerSeries.subst_add hsv, PowerSeries.subst_mul hsu,
    PowerSeries.subst_mul hsv, PowerSeries.subst_pow hsu, PowerSeries.subst_pow hsv,
    PowerSeries.subst_X hsu, PowerSeries.subst_X hsv, PowerSeries.subst_coe hsu,
    PowerSeries.subst_coe hsv]
  have hXu : (PowerSeries.X : PowerSeries k) ∣ u := PowerSeries.X_dvd_iff.mpr hu
  have hXv : (PowerSeries.X : PowerSeries k) ∣ v := PowerSeries.X_dvd_iff.mpr hv
  have h1 : (PowerSeries.X : PowerSeries k) ^ n ∣
      (Polynomial.aeval u (PowerSeries.trunc n χ) : PowerSeries k)
        - Polynomial.aeval v (PowerSeries.trunc n χ) := by
    refine dvd_trans huv ?_
    rw [Polynomial.aeval_def, Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.eval_map]
    exact Polynomial.sub_dvd_eval_sub u v _
  have h2 : (PowerSeries.X : PowerSeries k) ^ n ∣
      u ^ n * (ρ.subst u : PowerSeries k) - v ^ n * (ρ.subst v : PowerSeries k) :=
    dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXu n) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXv n) _)
  have := dvd_add h1 h2
  convert this using 1
  ring
end GlobalTheory.TaylorSubst
