-- Prove2me | solution 1 for Kyprianou.Ch06.snUBVLadderDriftAndActivity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:47:51.820104+00:00
-- url     : https://prove2.me/submissions/037dd49f-4c1b-47b0-9d65-5a6af2797fce

import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_46.hex_e5.Thm_Kyprianou_Ch08_StageB_source_result8_6_zero_discount_v3_unbounded_superlinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Kyprianou.Ch08 ProbabilityTheory Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal) :
    (drift = 0) ∧ ladderJump (Set.Ioi 0) = ⊤ := by
  let Z : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  have hZeq : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t = 0
    · simp [Z, ht, hw]
    · simp [Z, ht]
  have hZlaw := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨T, hb, hs2, hnu, hLK⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hneg : nu (Ici 0) = 0 := by
    have hu : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
      ext y
      simp [le_iff_lt_or_eq, eq_comm]
    rw [hu]
    apply le_antisymm _ bot_le
    calc
      nu (Ioi 0 ∪ {0}) ≤ nu (Ioi 0) + nu {0} := measure_union_le _ _
      _ = 0 := by rw [hNoPositiveJumps, hTriplet.1, add_zero]
  have hZLK (t : NNReal) (xi : ℝ) :
      charFun (P.map (Z t)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    rw [Measure.map_congr (show Z t =ᵐ[P] X t from hZeq.mono (fun w hw => hw t))]
    exact hLK t xi
  have hZlap (t : NNReal) (l : NNReal) :
      (∫ w, Real.exp ((l : ℝ) * Z t w) ∂P) = Real.exp ((t : ℝ) * psi l) := by
    rw [integral_congr_ae (hZeq.mono (fun w hw => congrArg
      (fun z => Real.exp ((l : ℝ) * z)) (hw t)))]
    exact hLaplace t l
  have hZint (t l : NNReal) : Integrable (fun w => Real.exp ((l : ℝ) * Z t w)) P := by
    by_contra h
    exact (Real.exp_ne_zero _) ((hZlap t l).symm.trans (integral_undef h))
  have hanti : ¬ (∀ᵐ w ∂P, Antitone (fun t : NNReal => Z t w)) := by
    intro h
    have hle : (∫ w, Real.exp ((Phi 1 : ℝ) * Z 1 w) ∂P) ≤ ∫ _ : Omega, (1 : ℝ) ∂P := by
      apply integral_mono_ae (hZint 1 (Phi 1)) (integrable_const 1)
      filter_upwards [h] with w hw
      have hz : Z 1 w ≤ 0 := by simpa [Z] using hw (show (0 : NNReal) ≤ 1 by norm_num)
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)
    rw [hZlap, hRightInverse] at hle
    norm_num at hle
  let D : SpectrallyNegativeModel Omega P :=
    ⟨Z, hZlaw, T, hZLK, by simpa [hnu] using hneg, Real.sqrt sigma2, Real.sqrt_nonneg _,
      by rw [Real.sq_sqrt (by positivity), hs2], hanti⟩
  let psiR : ℝ → ℝ := fun a => psi a.toNNReal
  have hLap : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) psiR := by
    intro a t ha ht
    have hc : (a.toNNReal : ℝ) = a := Real.coe_toNNReal _ ha
    refine ⟨by simpa [D, SpectrallyNegativeModel.toData, hc] using hZint t a.toNNReal, ?_⟩
    change psi a.toNNReal = Real.log (∫ w, Real.exp (a * Z t w) ∂P) / (t : ℝ)
    rw [← hc, hZlap, Real.log_exp]
    field_simp <;> simp [max_eq_left ha]
  have hnbv : ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure := by
    intro h
    apply hUnboundedVariation
    have hzero : sigma2 = 0 := by
      have hsq := D.gaussianVarianceMatch
      rw [h.1, zero_pow (by decide : (2 : ℕ) ≠ 0), hs2] at hsq
      exact_mod_cast hsq.symm
    have hs : {y : ℝ | |y| < 1} =ᵐ[nu] Ioo (-1) 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hneg] with y hy
      have hy' : y < 0 := lt_of_not_ge hy
      apply propext
      change |y| < 1 ↔ -1 < y ∧ y < 0
      rw [abs_lt]
      simp [hy', hy'.trans zero_lt_one]
    refine ⟨hzero, ?_⟩
    rw [Measure.restrict_congr_set hs]
    simpa [D, hnu] using h.2
  have hg := Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_unbounded_superlinear
    P D psiR hLap hnbv
  have hPhi (a : NNReal) : (drift : ℝ) * (a : ℝ) ≤ (Phi a : ℝ) := by
    rw [hLadderExponent]
    linarith [kill.property, ENNReal.toReal_nonneg
      (a := ∫⁻ y : NNReal, ENNReal.ofReal (1 - Real.exp (-(a : ℝ) * (y : ℝ))) ∂ladderJump)]
  have hd : drift = 0 := by
    by_contra hn
    have hp : 0 < (drift : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hn)
    obtain ⟨B, hB, hG⟩ := hg (1 / (drift : ℝ))
    let a : NNReal := Real.toNNReal ((B + 1) / (drift : ℝ))
    have ha : (a : ℝ) = (B + 1) / (drift : ℝ) :=
      Real.coe_toNNReal _ (by positivity)
    have hge := hPhi a
    have hbig : B ≤ (Phi a : ℝ) := by
      rw [ha] at hge
      have hmul : (drift : ℝ) * ((B + 1) / (drift : ℝ)) = B + 1 := by field_simp
      rw [hmul] at hge
      linarith
    have hpos : 0 < (Phi a : ℝ) := by linarith
    have hh := hG (Phi a : ℝ) hbig
    change 1 / (drift : ℝ) < psi ((Phi a : ℝ).toNNReal) / (Phi a : ℝ) at hh
    rw [Real.toNNReal_coe, hRightInverse] at hh
    have hc := (lt_div_iff₀ hpos).mp hh
    have hh' : (1 / (drift : ℝ)) * (Phi a : ℝ) = (Phi a : ℝ) / (drift : ℝ) := by ring
    rw [hh'] at hc
    exact (not_lt_of_ge hge) (by
      rw [mul_comm]
      exact (div_lt_iff₀ hp).mp hc)
  refine ⟨hd, ?_⟩
  by_contra hf
  have hu : ladderJump univ = ladderJump (Ioi 0) := by
    have he : (univ : Set NNReal) = Ioi 0 ∪ {0} := by
      ext y
      simp
    rw [he, measure_union (by simp) (measurableSet_singleton 0), hLadderMeasure.1, add_zero]
  have hfin : ladderJump univ ≠ ⊤ := by rwa [hu]
  let B : NNReal := kill + (ladderJump univ).toNNReal
  have hB (a : NNReal) : Phi a ≤ B := by
    have hh : (∫⁻ y : NNReal, ENNReal.ofReal
        (1 - Real.exp (-(a : ℝ) * (y : ℝ))) ∂ladderJump) ≤ ladderJump univ := by
      calc
        _ ≤ ∫⁻ _ : NNReal, (1 : ENNReal) ∂ladderJump := by
          apply lintegral_mono
          intro y
          exact ENNReal.ofReal_le_one.mpr (by linarith [Real.exp_pos (-(a : ℝ) * (y : ℝ))])
        _ = _ := by simp
    have hreal := ENNReal.toReal_mono hfin hh
    exact_mod_cast (show (Phi a : ℝ) ≤ (B : ℝ) from by
      change (Phi a : ℝ) ≤ (kill : ℝ) + (ladderJump univ).toReal
      rw [hLadderExponent, hd]
      simp only [NNReal.coe_zero, zero_mul, add_zero]
      linarith)
  have hbound (a : NNReal) (ha : a ≤ B) :
      Real.exp (psi a) ≤ 1 + Real.exp (psi B) := by
    have hh : (∫ w, Real.exp ((a : ℝ) * Z 1 w) ∂P) ≤
        ∫ w, (1 + Real.exp ((B : ℝ) * Z 1 w)) ∂P := by
      apply integral_mono (hZint 1 a) ((integrable_const 1).add (hZint 1 B))
      intro w
      change Real.exp ((a : ℝ) * Z 1 w) ≤ 1 + Real.exp ((B : ℝ) * Z 1 w)
      by_cases hw : 0 ≤ Z 1 w
      · have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (show (a : ℝ) ≤ (B : ℝ) by exact_mod_cast ha) hw)
        linarith
      · have hm := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (a : ℝ)) (le_of_not_ge hw))
        linarith [Real.exp_pos ((B : ℝ) * Z 1 w)]
    rw [integral_add (integrable_const 1) (hZint 1 B), hZlap, hZlap] at hh
    simpa using hh
  let a : NNReal := Real.toNNReal (1 + Real.exp (psi B))
  have ha : (a : ℝ) = 1 + Real.exp (psi B) := Real.coe_toNNReal _ (by positivity)
  have hh := hbound (Phi a) (hB a)
  rw [hRightInverse, ha] at hh
  linarith [Real.add_one_le_exp (1 + Real.exp (psi B))]
