-- Prove2me | solution 1 for GlobalTheory.T.normalisedThetaFamily_normalised_at_standardPrime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:00:24.062633+00:00
-- url     : https://prove2.me/submissions/6b5de99a-0c4f-48f7-a236-9bceda23b419

import Mathlib
import Definitions.hex_19.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAtStandardPrime
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_4d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAtStandardPrimeStatement
import Theorems.hex_ed.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_chiFacUnit
import Theorems.hex_0e.hex_5b.Thm_Formalism_L2_Ker_Base_stdOK
import Theorems.hex_f5.hex_c9.Thm_Formalism_L2_Ker_Base_thMM_spec
import Theorems.hex_2b.hex_07.Thm_Formalism_L2_Ker_KS_Lat_eNat_laF
import Theorems.hex_bf.hex_fd.Thm_Formalism_L2_Ker_KS_Lat_isLat_laF
import Theorems.hex_aa.hex_e3.Thm_Formalism_L2_Ker_KS_Lat_odd_of_cmOK
import Theorems.hex_69.hex_8e.Thm_Formalism_L2_Ker_KS_Lat_posDef_hSc
import Theorems.hex_f4.hex_46.Thm_Formalism_L2_Ker_KS_Lat_sc_pos
import Theorems.hex_56.hex_3a.Thm_Formalism_L2_Ker_KS_Lat_selfDual_laF
import Theorems.hex_c1.hex_dc.Thm_Formalism_L2_Ker_KS_Lat_theta_laF
import Theorems.hex_57.hex_6e.Thm_Formalism_L2_Ker_KS_cmBase_isCm
import Theorems.hex_bd.hex_53.Thm_Formalism_L2_Ker_KS_eNat_reBase
import Theorems.hex_15.hex_fe.Thm_Formalism_L2_Ker_KS_exists_cmOK
import Theorems.hex_ac.hex_b8.Thm_Formalism_L2_Ker_KS_half_period_unique_CM
import Theorems.hex_3d.hex_a3.Thm_Formalism_L2_Ker_KS_inter_pb
import Theorems.hex_af.hex_08.Thm_Formalism_L2_Ker_KS_locNorm_thF_of
import Theorems.hex_f0.hex_51.Thm_Formalism_L2_Ker_KS_relIdx_pb
import Theorems.hex_92.hex_c3.Thm_Formalism_L2_Ker_KS_selfDual_pb
import Theorems.hex_02.hex_81.Thm_Formalism_L2_Ker_KS_stdH_congr
import Theorems.hex_60.hex_0b.Thm_Formalism_L2_Ker_KS_th_pb
import Theorems.hex_79.hex_d3.Thm_Formalism_L2_Th1_H_CmData_isSelfDual_matH_blk4_pow4
import Theorems.hex_0c.hex_ae.Thm_Formalism_L2_Th1_H_CmData_selfDual_img
import Theorems.hex_92.hex_b5.Thm_Formalism_L2_Th1_H_KR_imgLat_trans
import Theorems.hex_4d.hex_bc.Thm_Formalism_L2_Th1_H_KR_norm_mul_eq_one
import Theorems.hex_da.hex_8b.Thm_Formalism_L2_Th1_H_kernelRatio
import Theorems.hex_6d.hex_5e.Thm_Formalism_L2_Th1_H_localStandard
import Theorems.hex_fc.hex_43.Thm_Formalism_L2_Th1_H_product_theta_mem
import Theorems.hex_ba.hex_90.Thm_Formalism_L2_Th1_H_stdDataCm
import Theorems.hex_dc.hex_37.Thm_GlobalTheory_FourthRootStd_hst
import Theorems.hex_07.hex_2f.Thm_GlobalTheory_T_kappa_norm_at_splitPrimes
import Theorems.hex_fc.hex_6d.Thm_GlobalTheory_T_localNormalisation_intertwiner_prime_index
import Theorems.hex_9a.hex_ab.Thm_GlobalTheory_T_localNormalisation_tensorPowers
import Theorems.hex_be.hex_59.Thm_GlobalTheory_T_localNormalization_integral_scalar
import Theorems.hex_46.hex_20.Thm_GlobalTheory_ThLoc_KapNonSplit_norm_add_of_lt
import Theorems.hex_fe.hex_13.Thm_GlobalTheory_ThLoc_KapNonSplit_norm_four_le
import Theorems.hex_d7.hex_23.Thm_GlobalTheory_ThLoc_KapNonSplit_norm_unit
import Theorems.hex_4b.hex_56.Thm_GlobalTheory_ThLoc_KapNonSplit_odd_of_cmOK
import Theorems.hex_5a.hex_d7.Thm_GlobalTheory_ThLoc_KapNonSplit_stable_latA
import Theorems.hex_b6.hex_18.Thm_GlobalTheory_ThLoc_LocMM_odd_of_cmOK
import Theorems.hex_62.hex_40.Thm_GlobalTheory_ThLoc_LocMM_selfDual_lamM
import Theorems.hex_58.hex_3e.Thm_GlobalTheory_ThLoc_LocMM_stable_lamM
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_ThLoc_LocStd_alphaQ_reix
import Theorems.hex_e5.hex_7a.Thm_GlobalTheory_ThLoc_LocStd_hOne_reix
import Theorems.hex_32.hex_48.Thm_GlobalTheory_ThLoc_LocStd_matH_reix
import Theorems.hex_3c.hex_65.Thm_GlobalTheory_ThLoc_LocStd_selfDual_lamM
import Theorems.hex_92.hex_4f.Thm_GlobalTheory_ThLoc_LocStd_stable_lamM
import Theorems.hex_c4.hex_67.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_detInK
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK kernel4 F0 stdLat alphaQ)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
section Re
open Formalism.L2.Th1.F (cmTheta)
variable (B : Base D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0)
end Re
end Formalism.L2.Ker.KS
end
end
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Classical
namespace Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (cmL CmOK kernel4 F0 stdLat alphaQ)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
section Re
open Formalism.L2.Th1.F (cmTheta)
variable (B : Base D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0)
end Re
end Formalism.L2.Ker.KS
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem norm_rt {D : D7} {γ₀ : IsoK D} (k : KapChoice γ₀) (l : ℕ) [Fact l.Prime] (ι : ℂ ≃+* ℂ_[l]) (p : ℕ)
    (hp : p.Prime) (hs : SplitK D p) (hpl : p ≠ l) : ‖ι (k.rt p)‖ = 1 := by
  have hh := k.rt_pow p hp hs
  obtain ⟨w, hw⟩ : ∃ w : 𝓞 D.host.K, w * k.pi p = (p : 𝓞 D.host.K) ^ classNumber D.host.K := by
    have hmem : (p : 𝓞 D.host.K) ^ classNumber D.host.K ∈ (k.pp p).asIdeal ^ classNumber D.host.K :=
      Ideal.pow_mem_pow (k.pp_over p hp hs) _
    rw [k.pi_gen p hp hs, Ideal.mem_span_singleton'] at hmem
    exact hmem
  have hpl' : ¬ l ∣ p ^ classNumber D.host.K := by
    intro h
    have h1 : l ∣ p := (Fact.out : l.Prime).dvd_of_dvd_pow h
    exact hpl (((Nat.prime_dvd_prime_iff_eq Fact.out hp).1 h1).symm)
  have hwK : (w : D.host.K) * (k.pi p : D.host.K) = ((p ^ classNumber D.host.K : ℕ) : D.host.K) := by
    have := congrArg (algebraMap (𝓞 D.host.K) D.host.K) hw
    simpa using this
  let fK : D.host.K →+* ℂ := D.host.φ₀.comp (algebraMap D.host.K D.host.E)
  let fK' : D.host.K →+* ℂ := D.host.φ₀.comp ((D.host.conj : D.host.E →+* D.host.E).comp (algebraMap D.host.K D.host.E))
  have hint : ∀ (g : D.host.K →+* ℂ) (x : 𝓞 D.host.K), IsIntegral ℤ (g (x : D.host.K)) := fun g x =>
    map_isIntegral_int g (NumberField.RingOfIntegers.isIntegral_coe x)
  have e : ∀ g : D.host.K →+* ℂ, ((p ^ classNumber D.host.K : ℕ) : ℂ) = g (k.pi p : D.host.K) * g (w : D.host.K) := by
    intro g
    rw [← map_natCast g, ← hwK, map_mul, mul_comm]
  have h1 : ‖ι (D.host.φ₀ (((k.pi p : 𝓞 D.host.K) : D.host.K) : D.host.E))‖ = 1 :=
    norm_unit l ι _ hpl' (hint fK (k.pi p)) (hint fK w) (e fK)
  have h2 : ‖ι (D.host.φ₀ (D.host.conj (((k.pi p : 𝓞 D.host.K) : D.host.K) : D.host.E)))‖ = 1 :=
    norm_unit l ι _ hpl' (hint fK' (k.pi p)) (hint fK' w) (e fK')
  have hpow : ‖ι (k.rt p)‖ ^ (2 * classNumber D.host.K) = 1 := by
    rw [← norm_pow, ← map_pow, hh, map_div₀, norm_div, h1, h2, div_one]
  have hc := NumberField.classNumber_pos D.host.K
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 hpow
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem norm_kappa {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (l : ℕ) [Fact l.Prime]
    (hl : ∀ p : ℕ, p.Prime → SplitK D p → p ≠ l) (ι : ℂ ≃+* ℂ_[l]) : ‖ι B.kappa‖ = 1 := by
  show ‖ι (∏ᶠ p : {p : ℕ // p.Prime ∧ SplitK D p}, B.kc.rt p ^ (-(B.kc.yP p)))‖ = 1
  refine finprod_induction (fun z => ‖ι z‖ = 1) (by simp) (fun x y hx hy => ?_) (fun p => ?_)
  · simp only [map_mul, norm_mul, hx, hy, one_mul]
  · simp only [map_zpow₀, norm_zpow]
    rw [norm_rt B.kc l ι p.1 p.2.1 p.2.2 (hl p.1 p.2.1 p.2.2), one_zpow]
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped ComplexConjugate
namespace GlobalTheory.TraceNormCoordinates
theorem exists_coords (b : ℤ) (d : ℕ) (hd : 0 < d) {x : ℂ} (hx : x ∈ PI.UnitaryGroupMassFormula.UnitDetRoot.KF b d) :
    ∃ p q : ℚ, x = (p : ℂ) + (q : ℂ) * (Complex.I * ((Real.sqrt d : ℝ) : ℂ)) := by
  set s : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ) with hs_def
  have hs : s * s = -(d : ℂ) := by
    have h2 : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      simp
    calc s * s = (Complex.I * Complex.I) * (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)) := by
          rw [hs_def]; ring
      _ = -(d : ℂ) := by rw [Complex.I_mul_I, h2]; ring
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨(b : ℚ) / 2, 1 / 2, ?_⟩
    simp only [PI.UnitDetRootDefs.cmTheta, hs_def]
    push_cast
    ring
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨p, q, rfl⟩ := ihx
    obtain ⟨p', q', rfl⟩ := ihy
    exact ⟨p + p', q + q', by push_cast; ring⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨p, q, rfl⟩ := ihx
    obtain ⟨p', q', rfl⟩ := ihy
    refine ⟨p * p' - d * q * q', p * q' + q * p', ?_⟩
    push_cast
    linear_combination (q : ℂ) * q' * hs
  | inv x _ ih =>
    obtain ⟨p, q, rfl⟩ := ih
    by_cases h0 : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h0
      exact ⟨0, 0, by simp⟩
    · have hN : p ^ 2 + d * q ^ 2 ≠ 0 := by
        intro hz
        apply h0
        have h1 : p ^ 2 = 0 := by nlinarith [sq_nonneg p, mul_nonneg hdq.le (sq_nonneg q)]
        have h2 : q ^ 2 = 0 := by nlinarith [sq_nonneg p, sq_nonneg q, mul_nonneg hdq.le (sq_nonneg q)]
        exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1, pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2⟩
      have hNc : ((p : ℂ) ^ 2 + (d : ℂ) * (q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hN
      refine ⟨p / (p ^ 2 + d * q ^ 2), -q / (p ^ 2 + d * q ^ 2), ?_⟩
      apply inv_eq_of_mul_eq_one_right
      clear_value s
      have e : ((p : ℂ) + q * s) * (((p / (p ^ 2 + d * q ^ 2) : ℚ) : ℂ) + ((-q / (p ^ 2 + d * q ^ 2) : ℚ) : ℂ) * s)
          = ((p : ℂ) ^ 2 - (q : ℂ) ^ 2 * (s * s)) / ((p : ℂ) ^ 2 + (d : ℂ) * (q : ℂ) ^ 2) := by
        push_cast
        ring
      rw [e, hs, div_eq_one_iff_eq hNc]
      ring
end GlobalTheory.TraceNormCoordinates
end
end
section
noncomputable section
open scoped ComplexConjugate
namespace GlobalTheory.TraceNormCoordinates
theorem norm_le_one_of_trace {F : Type*} [NormedField F] [IsUltrametricDist F] {y y' : F}
    (h : y * y' = 1) (ht : ‖y + y'‖ ≤ 1) : ‖y‖ ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have hn : ‖y‖ * ‖y'‖ = 1 := by rw [← norm_mul, h, norm_one]
  have hy' : ‖y'‖ < ‖y‖ := by nlinarith [norm_nonneg y', norm_nonneg y]
  have hmax := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hy')
  rw [hmax, max_eq_left hy'.le] at ht
  linarith
end GlobalTheory.TraceNormCoordinates
end
end
section
noncomputable section
open scoped ComplexConjugate
namespace GlobalTheory.TraceNormCoordinates
theorem norm_eq_one {a : ℕ} {b c : ℤ} {d : ℕ} (hok : PI.UnitDetRootDefs.CmOK a b c d) (l : ℕ)
    [inst : Fact (Nat.Prime l)]
    (hT : ∀ T v : ℚ_[l], T ^ 2 + (d : ℚ_[l]) * v ^ 2 = 4 → ‖T‖ ≤ 1)
    (ι : ℂ ≃+* ℂ_[l]) {x : ℂ} (hx : x ∈ PI.UnitaryGroupMassFormula.UnitDetRoot.KF b d) (h1 : x * conj x = 1) :
    ‖ι x‖ = 1 := by
  have hd : 0 < d := hok.2.2.2.pos
  obtain ⟨p, q, rfl⟩ := exists_coords b d hd hx
  set s : ℂ := Complex.I * ((Real.sqrt d : ℝ) : ℂ) with hs_def
  have hs : s * s = -(d : ℂ) := by
    have h2 : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = (d : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg d)]
      simp
    calc s * s = (Complex.I * Complex.I) * (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)) := by
          rw [hs_def]; ring
      _ = -(d : ℂ) := by rw [Complex.I_mul_I, h2]; ring
  have hcs : conj s = -s := by simp [hs_def]
  have hconj : conj ((p : ℂ) + (q : ℂ) * s) = (p : ℂ) - (q : ℂ) * s := by
    rw [map_add, map_mul, hcs, map_ratCast, map_ratCast]; ring
  rw [hconj] at h1

  have hpq : (p ^ 2 + d * q ^ 2 : ℚ) = 1 := by
    have : (((p ^ 2 + d * q ^ 2 : ℚ)) : ℂ) = 1 := by
      push_cast
      linear_combination h1 + (q : ℂ) ^ 2 * hs
    exact_mod_cast this
  have hT' : ‖((2 * p : ℚ) : ℚ_[l])‖ ≤ 1 := by
    apply hT _ ((2 * q : ℚ) : ℚ_[l])
    have : ((2 * p) ^ 2 + d * (2 * q) ^ 2 : ℚ) = 4 := by linear_combination 4 * hpq
    exact_mod_cast congrArg (fun r : ℚ => (r : ℚ_[l])) this
  set y := ι ((p : ℂ) + (q : ℂ) * s)
  set y' := ι ((p : ℂ) - (q : ℂ) * s)
  have hyy : y * y' = 1 := by rw [← map_mul, h1, map_one]
  have hnr : ∀ r : ℚ, ‖(r : ℂ_[l])‖ = ‖(r : ℚ_[l])‖ := by
    intro r
    rw [← PadicComplex.norm_extends', map_ratCast, PadicComplex.coe_eq, map_ratCast]
  have hsum : y + y' = ((2 * p : ℚ) : ℂ_[l]) := by
    rw [← map_add]
    have : (p : ℂ) + (q : ℂ) * s + ((p : ℂ) - (q : ℂ) * s) = ((2 * p : ℚ) : ℂ) := by push_cast; ring
    rw [this, map_ratCast]
  have htr : ‖y + y'‖ ≤ 1 := by rw [hsum, hnr]; exact hT'
  have hle : ‖y‖ ≤ 1 := norm_le_one_of_trace hyy htr
  have hle' : ‖y'‖ ≤ 1 := norm_le_one_of_trace (by rw [mul_comm]; exact hyy) (by rw [add_comm]; exact htr)
  have hn : ‖y‖ * ‖y'‖ = 1 := by rw [← norm_mul, hyy, norm_one]
  nlinarith [norm_nonneg y, norm_nonneg y']
end GlobalTheory.TraceNormCoordinates
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem norm_of_normOne {a : ℕ} {b c : ℤ} {d : ℕ} (hok : PI.UnitDetRootDefs.CmOK a b c d) (l : ℕ) [Fact l.Prime]
    (hT : ∀ T v : ℚ_[l], T ^ 2 + (d : ℚ_[l]) * v ^ 2 = 4 → ‖T‖ ≤ 1) (ι : ℂ ≃+* ℂ_[l]) {x : ℂ}
    (hx : x ∈ PI.UnitaryGroupMassFormula.UnitDetRoot.KF b d) (h1 : x * conj x = 1) : ‖ι x‖ = 1 := by
  first
  | exact @_root_.GlobalTheory.TraceNormCoordinates.norm_eq_one
  | exact _root_.GlobalTheory.TraceNormCoordinates.norm_eq_one
  | (apply _root_.GlobalTheory.TraceNormCoordinates.norm_eq_one <;> assumption)
  | (intros; apply _root_.GlobalTheory.TraceNormCoordinates.norm_eq_one <;> assumption)
  | (intros; apply @_root_.GlobalTheory.TraceNormCoordinates.norm_eq_one <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.TraceNormCoordinates.norm_eq_one ..)
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem one_le_norm (l : ℕ) [Fact l.Prime] (d : ℕ) (hj : jacobiSym (-(d : ℤ)) l = -1) (w : ℚ_[l]) :
    1 ≤ ‖(1 : ℚ_[l]) + (d : ℚ_[l]) * w ^ 2‖ := by
  have hleg : legendreSym l (-(d : ℤ)) = -1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hj
  have hdz : ((d : ℕ) : ZMod l) ≠ 0 := by
    intro h0
    have h1 : legendreSym l (-(d : ℤ)) = 0 := by
      rw [legendreSym.eq_zero_iff]; push_cast; rw [h0, neg_zero]
    rw [h1] at hleg; norm_num at hleg
  have hnd : ¬ l ∣ d := fun h => hdz ((ZMod.natCast_eq_zero_iff d l).2 h)
  have hd1 : ‖(d : ℚ_[l])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hnd)
  by_contra hlt
  push Not at hlt
  rcases lt_trichotomy ‖w‖ 1 with h | h | h
  · have h2 : ‖(d : ℚ_[l]) * w ^ 2‖ < ‖(1 : ℚ_[l])‖ := by
      rw [norm_mul, norm_pow, hd1, one_mul, norm_one]; nlinarith [norm_nonneg w]
    rw [norm_add_of_lt h2, norm_one] at hlt
    exact lt_irrefl _ hlt
  · let W : ℤ_[l] := ⟨w, h.le⟩
    have hZ : ‖(1 : ℤ_[l]) + (d : ℤ_[l]) * W ^ 2‖ < 1 := by
      rw [PadicInt.norm_def]
      push_cast
      exact hlt
    have hmem : (1 : ℤ_[l]) + (d : ℤ_[l]) * W ^ 2 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
      rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
      exact hZ
    rw [RingHom.mem_ker, map_add, map_one, map_mul, map_pow, map_natCast] at hmem
    set z := PadicInt.toZMod W with hzdef
    have hz : z ≠ 0 := by
      intro h0
      rw [h0] at hmem
      simp at hmem
    have h0 : ((-(d : ℤ) : ℤ) : ZMod l) ≠ 0 := by push_cast; exact neg_ne_zero.2 hdz
    have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod l) := by
      refine ⟨z⁻¹, ?_⟩
      push_cast
      field_simp
      linear_combination (-1 : ZMod l) * hmem
    have h3 := (legendreSym.eq_one_iff l h0).2 hsq
    rw [h3] at hleg
    norm_num at hleg
  · have h2 : ‖(1 : ℚ_[l])‖ < ‖(d : ℚ_[l]) * w ^ 2‖ := by
      rw [norm_mul, norm_pow, hd1, one_mul, norm_one]; nlinarith [norm_nonneg w]
    rw [add_comm, norm_add_of_lt h2, norm_mul, norm_pow, hd1, one_mul] at hlt
    nlinarith [norm_nonneg w]
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem trace_le_inert (l : ℕ) [Fact l.Prime] (d : ℕ) (hj : jacobiSym (-(d : ℤ)) l = -1) (T v : ℚ_[l])
    (h : T ^ 2 + (d : ℚ_[l]) * v ^ 2 = 4) : ‖T‖ ≤ 1 := by
  by_contra hbig
  push Not at hbig
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hbig
    linarith
  have key := one_le_norm l d hj (v / T)
  have e : (1 : ℚ_[l]) + (d : ℚ_[l]) * (v / T) ^ 2 = 4 / T ^ 2 := by
    field_simp
    linear_combination h
  rw [e, norm_div, norm_pow] at key
  have hpos : 0 < ‖T‖ ^ 2 := by positivity
  have : ‖(4 : ℚ_[l])‖ / ‖T‖ ^ 2 < 1 := by
    rw [div_lt_one hpos]
    nlinarith [norm_four_le l]
  linarith
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem trace_le_ramified (l : ℕ) [Fact l.Prime] (T v : ℚ_[l])
    (h : T ^ 2 + (l : ℚ_[l]) * v ^ 2 = 4) : ‖T‖ ≤ 1 := by
  by_contra hbig
  push Not at hbig
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hT0 : T ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hbig
    linarith
  have hT2 : 1 < ‖T ^ 2‖ := by
    rw [norm_pow]; nlinarith
  have h4 : ‖(-4 : ℚ_[l])‖ < ‖T ^ 2‖ := by
    rw [norm_neg]; exact (norm_four_le l).trans_lt hT2
  have e : (l : ℚ_[l]) * v ^ 2 = -(T ^ 2 + (-4)) := by linear_combination h
  have hn : ‖(l : ℚ_[l]) * v ^ 2‖ = ‖T ^ 2‖ := by
    rw [e, norm_neg, norm_add_of_lt h4]
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0] at hn
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_zero] at hn
    rw [← hn] at hT2
    linarith
  rw [norm_mul, norm_pow, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hT0,
    Padic.norm_eq_zpow_neg_valuation hv0] at hn
  have hl0 : (l : ℝ) ≠ 0 := by positivity
  have e1 : (l : ℝ)⁻¹ * ((l : ℝ) ^ (-v.valuation)) ^ 2 = (l : ℝ) ^ (-1 - 2 * v.valuation) := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg_one, ← zpow_add₀ hl0]
    congr 1
    push_cast
    ring
  have e2 : ((l : ℝ) ^ (-T.valuation)) ^ 2 = (l : ℝ) ^ (-2 * T.valuation) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2] at hn
  have := zpow_right_injective₀ (by positivity : (0 : ℝ) < l) hl1.ne' hn
  omega
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
namespace GlobalTheory.ThLoc.KapNonSplit
theorem trace_le (D : D7) (l : ℕ) [Fact l.Prime] (hns : ¬ SplitK D l) (T v : ℚ_[l])
    (h : T ^ 2 + (D.host.d : ℚ_[l]) * v ^ 2 = 4) : ‖T‖ ≤ 1 := by
  have hdp : D.host.d.Prime := D.host.hyp.2.1
  have hl2 : l ≠ 2 := fun h2 => hns (Or.inl h2)
  have hj1 : jacobiSym (-(D.host.d : ℤ)) l ≠ 1 := fun h1 => hns (Or.inr h1)
  by_cases hdvd : l ∣ D.host.d
  · have e : l = D.host.d := (Nat.prime_dvd_prime_iff_eq Fact.out hdp).1 hdvd
    rw [← e] at h
    exact trace_le_ramified l T v h
  · have hz : ((-(D.host.d : ℤ) : ℤ) : ZMod l) ≠ 0 := by
      push_cast
      exact neg_ne_zero.2 fun h0 => hdvd ((ZMod.natCast_eq_zero_iff _ l).1 h0)
    have hj : jacobiSym (-(D.host.d : ℤ)) l = -1 := by
      rcases legendreSym.eq_one_or_neg_one l hz with h1 | h1
      · rw [jacobiSym.legendreSym.to_jacobiSym] at h1
        exact absurd h1 hj1
      · rw [jacobiSym.legendreSym.to_jacobiSym] at h1
        exact h1
    exact trace_le_inert l _ hj T v h
end GlobalTheory.ThLoc.KapNonSplit
end
end
section
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv stdLat stdH relIdx imgLat pow4 StdData alphaQ IsSelfDual)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.F (cmTheta)
open GlobalTheory.ThLoc.KapNonSplit
theorem GlobalTheory.ThLoc.kappaNonSplit : ∀ D : D7, KappaOn (fun D p => ¬ SplitK D p) D := by
  intro D cc δ B hcc hδ l _ ι hns u hiso j1 _ j2
  have hnotl : ∀ p : ℕ, p.Prime → SplitK D p → p ≠ l := by
    intro p _ hs hpl
    subst hpl
    exact hns hs
  rw [norm_kappa B l hnotl ι, one_pow, one_mul]
  have hdp : D.host.d.Prime := D.host.hyp.2.1
  have hd : 0 < D.host.d := hdp.pos
  have hd8 : D.host.d % 8 = 7 := by
    have := D.host.hyp.2.2.2.1
    omega
  obtain ⟨a₀, b₀, c₀, ha, lam, hlam, hcm, hL⟩ := KS.exists_cmOK D.host.d hd hd8 hdp B.L (GlobalTheory.FourthRootStd.hst B)
  have hS : StdData B.L B.ω₀ (hOne B.L D.what₂.Tau) B.lamM (alphaQ B.cq (matH (hOne B.L D.what₂.Tau)))
    (alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau))) B.gC := B.stdOK hcc hδ
  have hsd : IsSelfDual (stdH B.L (Fin 4 × D.what₂.Tau)) B.latA := hS.selfDual
  have i1 : relIdx (stdLat B.L (Fin 4 × D.what₂.Tau)) B.latA ≠ 0 := hS.idx₁
  have i2 : relIdx B.latA (stdLat B.L (Fin 4 × D.what₂.Tau)) ≠ 0 := hS.idx₂
  have hsta := stable_latA B b₀ (odd_of_cmOK hcm)
  have eH := KS.stdH_congr hL.symm (Fin 4 × D.what₂.Tau)
  have eS : stdLat B.L (Fin 4 × D.what₂.Tau) = stdLat (cmL a₀ b₀ D.host.d ha hd lam hlam) (Fin 4 × D.what₂.Tau) := by
    unfold Formalism.L2.Th1.H.stdLat
    rw [hL]
  rw [eH] at hiso hsd
  rw [eS] at j1 j2 i1 i2
  obtain ⟨hmem, hone⟩ := PI.UnitaryGroupMassFormula.UnitDetRoot.detInK a₀ b₀ c₀ D.host.d ha hd lam hlam (Fin 4 × D.what₂.Tau) B.latA
    ⟨hcm, hsd, hsta, i1, i2⟩ u ⟨hiso, j1, j2⟩
  exact norm_of_normOne hcm l (trace_le D l hns) ι hmem hone
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.kappa_on_nonsplit_primes : ∀ D : D7, KappaOn (fun D p => ¬ SplitK D p) D := by
  first | exact @GlobalTheory.ThLoc.kappaNonSplit | exact GlobalTheory.ThLoc.kappaNonSplit | (intros; apply GlobalTheory.ThLoc.kappaNonSplit <;> assumption)
end
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace GlobalTheory.ThLoc.LocMM
theorem kappaAt {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc)
    (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : B.KappaAt p ι := by
  by_cases hs : SplitK D p
  · exact GlobalTheory.T.kappa_norm_at_splitPrimes D cc δ B hcc hδ p ι hs
  · exact GlobalTheory.T.kappa_on_nonsplit_primes D cc δ B hcc hδ p ι hs
end GlobalTheory.ThLoc.LocMM
end
end
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
namespace GlobalTheory.ThLoc.LocMM
theorem locNormMM : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
    ∀ (B : Base D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0),
    CmOK a₀ b₀ c₀ D.host.d → B.IsCm a₀ b₀ ha hd lam hlam →
    ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]), B.LocNormMM a₀ b₀ ha hd lam hlam p ι := by
  intro D cc δ hcc hδ B a₀ b₀ c₀ ha hd lam hlam hcm hB l _ ι
  have hK : B.KappaAt l ι := kappaAt B hcc hδ l ι
  obtain ⟨hL, hω⟩ := hB
  have hS : StdData B.L B.ω₀ (hOne B.L D.what₂.Tau) B.lamM (alphaQ B.cq (matH (hOne B.L D.what₂.Tau)))
    (alphaQ B.cq (stdH B.L (Fin 4 × D.what₂.Tau))) B.gC := B.stdOK hcc hδ
  have hsd := selfDual_lamM B hcc hδ
  have hst := stable_lamM B b₀ (odd_of_cmOK hcm)
  have hspec := B.thMM_spec (B.stdOK hcc hδ)
  have h2 : tens4 B.thMM = B.kappa • kernel4 B.L B.ω₀ B.lamM
      (alphaQ (Real.sqrt D.host.d / 2) (stdH B.L (Fin 4 × D.what₂.Tau))) B.gC := hspec.2
  have iso := hS.isom
  have i1 := hS.idx₁
  have i2 := hS.idx₂
  unfold Base.KappaAt Base.latA at hK
  unfold Base.LocNormMM LocNorm
  rw [hω] at h2
  rw [hL] at h2 hK iso i1 i2 hsd ⊢
  have hsda := CmData.selfDual_img _ _ B.gC iso _ (CmData.isSelfDual_matH_blk4_pow4 _ B.lamM hsd)
  have hsta : ∀ x ∈ imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM),
      cmTheta b₀ D.host.d • x ∈ imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (pow4 B.lamM) := by
    rintro x ⟨x', hx', rfl⟩
    refine ⟨cmTheta b₀ D.host.d • x', fun a' => hst _ (hx' a'), ?_⟩
    simp
  obtain ⟨u, huiso, hufix, j1, jl, j2⟩ := localStandard a₀ b₀ c₀ D.host.d ha hd lam hlam hcm (Fin 4 × D.what₂.Tau) _
    hsda hsta i1 i2 l Fact.out
  have hκu := hK u huiso j1 jl j2
  rw [← KR.imgLat_trans] at j1 jl j2
  have hg₁ : IsIsom (matH (blk4 (hOne (cmL a₀ b₀ D.host.d ha hd lam hlam) D.what₂.Tau)))
      (stdH (cmL a₀ b₀ D.host.d ha hd lam hlam) (Fin 4 × D.what₂.Tau))
      ((B.gC.trans u : (Fin 4 × D.what₂.Tau → ℂ) ≃ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) :
        (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) := by
    intro x y
    have h1 := huiso (B.gC x) (B.gC y)
    have h0 := iso x y
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply] at h0 h1 ⊢
    rw [h1, h0]
  have D0 := stdDataCm a₀ b₀ c₀ D.host.d ha hd lam hlam hcm.1 hcm.2.1 hcm.2.2.1 D.what₂.Tau _ B.lamM B.gC iso hsd hst i1 i2
  have D1 := stdDataCm a₀ b₀ c₀ D.host.d ha hd lam hlam hcm.1 hcm.2.1 hcm.2.2.1 D.what₂.Tau _ B.lamM (B.gC.trans u) hg₁
    hsd hst j1 j2
  have hcomp : B.gC.symm.trans (B.gC.trans u) = u := by
    ext x
    simp
  have hfix : ∀ x, (B.gC.trans u) x = B.gC x → x = 0 := by
    intro x hx
    have h1 : B.gC x = 0 := hufix _ hx
    simpa using congrArg B.gC.symm h1
  rw [← hcomp] at hκu
  obtain ⟨c, hc8, hc⟩ := kernelRatio _ _ D.what₂.Tau _ B.lamM _ _ B.gC (B.gC.trans u) D0 D1 hfix
  refine ⟨B.gC.trans u, B.kappa * c, hg₁, jl, j2, (KR.norm_mul_eq_one ι B.kappa c _ hc8 hκu).le, ?_⟩
  rw [h2, hc, smul_smul]
end GlobalTheory.ThLoc.LocMM
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.curveIdeal_baseThetaVector_normalised_every_place : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (B : Base D cc δ) (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0), CmOK a₀ b₀ c₀ D.host.d → B.IsCm a₀ b₀ ha hd lam hlam → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]), B.LocNormMM a₀ b₀ ha hd lam hlam p ι := by
  first | exact @GlobalTheory.ThLoc.LocMM.locNormMM | exact GlobalTheory.ThLoc.LocMM.locNormMM | (intros; apply GlobalTheory.ThLoc.LocMM.locNormMM <;> assumption)
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
noncomputable section
open scoped BigOperators ComplexConjugate
namespace GlobalTheory.ThLoc.LocStd
open Formalism.L2.Th1.H (Sesq IsSelfDual IsHerm dualLat altE Th alphaQ blk4 pow4 slice imgLat)
open Formalism.L2.Th1.F (cmTheta)
section Reindex₂
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] (σ : n' ≃ n)
theorem locNorm_reix (a₀ : ℕ) (b₀ c₀ : ℤ) (dK : ℕ) (ha : 0 < a₀) (hdK : 0 < dK) (lam : ℂ) (hlam : lam ≠ 0)
    (hcm : CmOK a₀ b₀ c₀ dK) (h : Matrix n n ℂ) (h' : Matrix n' n' ℂ) (hh : ∀ i j, h' i j = h (σ i) (σ j))
    (Λ : AddSubgroup (n → ℂ)) (hSD : IsSelfDual (matH h) Λ) (hSt : ∀ x ∈ Λ, cmTheta b₀ dK • x ∈ Λ)
    (θ : (n → ℂ) → ℂ) (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
    (H : LocNorm a₀ b₀ dK ha hdK lam hlam h Λ θ p ι) :
    LocNorm a₀ b₀ dK ha hdK lam hlam h' (Λ.comap (reixE σ).toLinearMap.toAddMonoidHom) (fun z => θ (reixE σ z)) p ι := by
  obtain ⟨g₁, ε, hiso, hnd, hidx, hε, hker⟩ := H
  set σ₄ : Fin 4 × n' ≃ Fin 4 × n := Equiv.prodCongr (Equiv.refl _) σ with hσ₄
  set E4 := reixE σ₄ with hE4
  set L₀ := cmL a₀ b₀ dK ha hdK lam hlam with hL₀
  have hblk : ∀ w w', blk4 h' w w' = blk4 h (σ₄ w) (σ₄ w') := by
    intro w w'
    simp only [blk4, hσ₄, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_fst, Prod.map_snd, id, hh]
  have hstd : ∀ w w' : Fin 4 × n', (((Formalism.L2.Th1.F.area L₀ : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 4 × n') (Fin 4 × n') ℂ)) w w' =
      (((Formalism.L2.Th1.F.area L₀ : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin 4 × n) (Fin 4 × n) ℂ)) (σ₄ w) (σ₄ w') := by
    intro w w'
    simp only [Matrix.smul_apply, Matrix.one_apply, σ₄.injective.eq_iff]
  have hHs : ∀ x y, Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n') x y = Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n) (E4 x) (E4 y) :=
    matH_reix σ₄ _ _ hstd
  have hHb : ∀ x y, matH (blk4 h') x y = matH (blk4 h) (E4 x) (E4 y) := matH_reix σ₄ _ _ hblk
  let g₁' : (Fin 4 × n' → ℂ) ≃ₗ[ℂ] (Fin 4 × n' → ℂ) := E4.trans (g₁.trans E4.symm)
  have hg : ∀ z, E4 (g₁' z) = g₁ (E4 z) := fun z => by simp [g₁']
  have hP : pow4 (Λ.comap (reixE σ).toLinearMap.toAddMonoidHom) = (pow4 Λ).comap E4.toLinearMap.toAddMonoidHom := by
    ext z
    exact Iff.rfl
  have hS : Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n') =
      (Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n)).comap E4.toLinearMap.toAddMonoidHom := by
    ext z
    simp only [Formalism.L2.Th1.H.stdLat, AddSubgroup.mem_comap, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hz w
      exact hz _
    · intro hz w
      have h1 := hz (σ₄ w)
      have e : (E4.toLinearMap.toAddMonoidHom z) (σ₄ w) = z w := by
        show z (σ₄.symm (σ₄ w)) = z w
        rw [σ₄.symm_apply_apply]
      rwa [e] at h1
  have hI : imgLat (g₁' : (Fin 4 × n' → ℂ) →ₗ[ℂ] (Fin 4 × n' → ℂ)) (pow4 (Λ.comap (reixE σ).toLinearMap.toAddMonoidHom)) =
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)).comap E4.toLinearMap.toAddMonoidHom := by
    rw [hP]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E4 x, hx, (hg x).symm⟩
    · rintro ⟨y, hy, hyz⟩
      refine ⟨E4.symm y, ?_, ?_⟩
      · show E4 (E4.symm y) ∈ pow4 Λ
        rw [LinearEquiv.apply_symm_apply]
        exact hy
      · show g₁' (E4.symm y) = z
        apply E4.injective
        rw [hg, LinearEquiv.apply_symm_apply]
        exact hyz
  have hnz : Formalism.L2.Th1.H.relIdx (Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n))
      (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) ≠ 0 := fun h0 => hnd (h0 ▸ dvd_zero p)
  have SD := Formalism.L2.Th1.H.stdDataCm a₀ b₀ c₀ dK ha hdK lam hlam hcm.1 hcm.2.1 hcm.2.2.1 n h Λ g₁ hiso hSD hSt hnz hidx
  have hF := (Formalism.L2.Th1.H.product_theta_mem L₀ (lam * a₀) (Fin 4 × n) SD.per SD.half _ SD.betaStd).1.2
  have hF0 : Formalism.L2.Th1.H.F0 L₀ (lam * a₀) (Fin 4 × n') = fun v => Formalism.L2.Th1.H.F0 L₀ (lam * a₀) (Fin 4 × n) (E4 v) := by
    funext v
    exact (Equiv.prod_comp σ₄.symm (fun w' => Formalism.L2.Th1.F.th0 L₀ (lam * a₀ / 2) (v w'))).symm
  have hHerm : IsHerm (Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n)) := by
    intro x y
    show (∑ i, ∑ j, y i * _ * conj (x j)) = conj (∑ i, ∑ j, x i * _ * conj (y j))
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, map_sum, map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hα : ∀ x, alphaQ (Real.sqrt dK / 2) (Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n')) x =
      alphaQ (Real.sqrt dK / 2) (Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n)) (E4 x) := by
    intro x
    simp only [alphaQ, Formalism.L2.Th1.H.qOf, hHs]
  have e1 := Formalism.L2.Ker.KS.inter_pb E4 _ _ hHs hHerm (Formalism.L2.Th1.H.stdLat L₀ (Fin 4 × n))
    (imgLat (g₁ : (Fin 4 × n → ℂ) →ₗ[ℂ] (Fin 4 × n → ℂ)) (pow4 Λ)) _ _ (fun x _ => hα x) (fun x _ => hα x) SD.betaSemi hnz _ hF
  refine ⟨g₁', ε, ?_, ?_, ?_, hε, ?_⟩
  · intro x y
    show Formalism.L2.Th1.H.stdH L₀ (Fin 4 × n') (g₁' x) (g₁' y) = matH (blk4 h') x y
    rw [hHs, hg, hg, hHb]
    exact hiso (E4 x) (E4 y)
  · rw [hS, hI, Formalism.L2.Ker.KS.relIdx_pb]
    exact hnd
  · rw [hS, hI, Formalism.L2.Ker.KS.relIdx_pb]
    exact hidx
  · funext z
    have t1 : Formalism.L2.Th1.H.tens4 (fun z => θ (reixE σ z)) z = Formalism.L2.Th1.H.tens4 θ (E4 z) := rfl
    rw [t1, hker]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    unfold Formalism.L2.Th1.H.kernel4
    rw [hS, hI, hF0]
    have e2 := congrFun e1 (g₁' z)
    rw [hg] at e2
    exact e2.symm
end Reindex₂
end GlobalTheory.ThLoc.LocStd
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
noncomputable section
open scoped BigOperators ComplexConjugate
namespace GlobalTheory.ThLoc.LocStd
open Formalism.L2.Th1.H (Sesq IsSelfDual IsHerm dualLat altE Th alphaQ blk4 pow4 slice imgLat)
open Formalism.L2.Th1.F (cmTheta)
section Main
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
theorem latAt_std : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ (X : Fields) (s : Seam D X), s.Ok → ∀ (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0), CmOK a₀ b₀ c₀ D.host.d → (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc δ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), TaylorLogMetric.admitted D N N' L L' → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]), TaylorLogMetric.EqAt D p (StandardLatticesGL3.stdL D N) L → TaylorLogMetric.EqAt D p (StandardLatticesGL3.stdL D N') L' → GlobalTheory.ThLoc.LatAt a₀ b₀ c₀ D.host.d ha hd lam hlam (Formalism.L2.AlgTh.hSc X.Tau N N' (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹) (s.laF B.tor L L') (fun z => B.eNat χ N N' L L' (s.flatV N N' z)) p ι := by
  intro D cc δ hcc hδ B χ hχ X s hok a₀ b₀ c₀ ha hd lam hlam hcm hl N N' L L' hA p _ ι hL hL'
  have hb : Odd b₀ := Formalism.L2.Ker.KS.Lat.odd_of_cmOK hcm
  set B' := Formalism.L2.Ker.KS.cmBase B a₀ b₀ c₀ ha hd lam hlam hcm hl with hB'

  have hω : (B.ω₀ - lam * a₀) / 2 ∈ (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice := by
    have e : (1 - Complex.I * (Real.sqrt D.host.d : ℂ)) / 2 = 1 - cmTheta 1 D.host.d := by
      rw [Formalism.L2.Ker.KS.theta_val']; ring
    have h := Formalism.L2.Ker.KS.half_period_unique_CM a₀ b₀ c₀ D.host.d ha hd lam hlam hcm (B.ω₀ / 2)
      ((Formalism.L2.Ker.KS.mem_lam_iff a₀ b₀ ha hd lam hlam hl _).1 B.t0.1)
      (by rw [← Formalism.L2.Ker.KS.mem_lam_iff a₀ b₀ ha hd lam hlam hl, Formalism.L2.Ker.KS.theta_val']; exact B.t0.2.1)
      (by rw [← Formalism.L2.Ker.KS.mem_lam_iff a₀ b₀ ha hd lam hlam hl, ← e]; exact B.t0.2.2)
    have e2 : (B.ω₀ - lam * a₀) / 2 = B.ω₀ / 2 - lam * a₀ / 2 := by ring
    rw [e2]
    exact h
  have hE : B.eNat χ = B'.eNat χ := Formalism.L2.Ker.KS.eNat_reBase B _ hl _ _ hω χ
  have hT : B'.tor = B.tor := rfl

  have hH : ∀ x y, matH (hOne B'.L X.Tau) x y = matH (hOne B'.L D.what₂.Tau) (reixE s.iT x) (reixE s.iT y) :=
    matH_reix s.iT _ _ (hOne_reix s B'.L)
  have hSDM : IsSelfDual (matH (hOne B'.L X.Tau)) (Formalism.L2.Ker.KS.lamM' s B') :=
    Formalism.L2.Ker.KS.selfDual_pb (reixE s.iT) _ _ hH (selfDual_lamM B' hcc hδ)
  have hStM : ∀ x ∈ Formalism.L2.Ker.KS.lamM' s B', cmTheta b₀ D.host.d • x ∈ Formalism.L2.Ker.KS.lamM' s B' := by
    intro x hx
    show reixE s.iT (cmTheta b₀ D.host.d • x) ∈ B'.lamM
    rw [map_smul]
    exact stable_lamM B' b₀ hb _ hx
  have hThM : Formalism.L2.Ker.KS.thM' s B' ∈ Th (matH (hOne B'.L X.Tau))
      (alphaQ (Real.sqrt D.host.d / 2) (matH (hOne B'.L X.Tau))) (Formalism.L2.Ker.KS.lamM' s B') :=
    Formalism.L2.Ker.KS.th_pb (reixE s.iT) _ _ hH (fun x _ => alphaQ_reix s B'.L _ x)
      (B'.thMM_spec (B'.stdOK hcc hδ)).1
  have hMM0 := GlobalTheory.T.curveIdeal_baseThetaVector_normalised_every_place D cc δ hcc hδ B' a₀ b₀ c₀ ha hd lam hlam hcm
    (Formalism.L2.Ker.KS.cmBase_isCm B a₀ b₀ c₀ ha hd lam hlam hcm hl) p ι
  have hMM : LocNorm a₀ b₀ D.host.d ha hd lam hlam (hOne B'.L X.Tau) (Formalism.L2.Ker.KS.lamM' s B')
      (Formalism.L2.Ker.KS.thM' s B') p ι :=
    locNorm_reix s.iT a₀ b₀ c₀ D.host.d ha hd lam hlam hcm _ _ (hOne_reix s B'.L) _ (selfDual_lamM B' hcc hδ)
      (stable_lamM B' b₀ hb) _ p ι hMM0

  have hχu : ‖ι (Base.chiFac χ N N' L L')‖ ≤ 1 := by
    let lm : TaylorLogMetric.Qbar →+* ℂ_[p] := (ι : ℂ →+* ℂ_[p]).comp (TaylorLogMetric.Qbar).val.toRingHom
    obtain ⟨h1, h2⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC.chiFacUnit χ hχ p lm N N' L L' hA hL hL'
    have e : TaylorLogMetric.lamC lm (Base.chiFac χ N N' L L') = ι (Base.chiFac χ N N' L L') := by
      simp only [TaylorLogMetric.lamC, dif_pos h1]
      rfl
    rw [← e, h2]
  have key := Formalism.L2.Ker.KS.locNorm_thF_of s B' GlobalTheory.T.localNormalization_integral_scalar GlobalTheory.T.localNormalisation_tensorPowers GlobalTheory.T.localNormalisation_intertwiner_prime_index χ a₀ b₀ c₀ ha hd lam hlam p ι
    hcc hδ hcm hSDM hStM hThM hMM (Formalism.L2.Ker.KS.Lat.posDef_hSc (Formalism.L2.Ker.KS.Lat.sc_pos B) N N')
    (fun L L' h => Formalism.L2.Ker.KS.Lat.isLat_laF s B' hcc hδ h)
    (fun L L' h x hx => Formalism.L2.Ker.KS.Lat.theta_laF s B' hb hx) hA hL hL' hχu
  rw [← hE, hT] at key
  exact ⟨hcm, Formalism.L2.Ker.KS.Lat.selfDual_laF s B hcc hδ hA, fun x hx => Formalism.L2.Ker.KS.Lat.theta_laF s B hb hx,
    Formalism.L2.Ker.KS.Lat.eNat_laF s B hcc hδ χ hA, key⟩
end Main
end GlobalTheory.ThLoc.LocStd
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ), TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (B : Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ), TaylorLogMetric.IsChi D χ → ∀ (X : Fields) (s : Seam D X), s.Ok → ∀ (a₀ : ℕ) (b₀ c₀ : ℤ) (ha : 0 < a₀) (hd : 0 < D.host.d) (lam : ℂ) (hlam : lam ≠ 0), CmOK a₀ b₀ c₀ D.host.d → (cmL a₀ b₀ D.host.d ha hd lam hlam).lattice.toAddSubgroup = TaylorLogMetric.lamOf D cc δ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), TaylorLogMetric.admitted D N N' L L' → ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]), TaylorLogMetric.EqAt D p (StandardLatticesGL3.stdL D N) L → TaylorLogMetric.EqAt D p (StandardLatticesGL3.stdL D N') L' → GlobalTheory.ThLoc.LatAt a₀ b₀ c₀ D.host.d ha hd lam hlam (Formalism.L2.AlgTh.hSc X.Tau N N' (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ))⁻¹) (s.laF B.tor L L') (fun z => B.eNat χ N N' L L' (s.flatV N N' z)) p ι := by
  first | exact @GlobalTheory.ThLoc.LocStd.latAt_std | exact GlobalTheory.ThLoc.LocStd.latAt_std | (intros; apply GlobalTheory.ThLoc.LocStd.latAt_std <;> assumption)
