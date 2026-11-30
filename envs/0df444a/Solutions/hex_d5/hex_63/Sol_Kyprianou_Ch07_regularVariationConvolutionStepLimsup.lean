-- Prove2me | solution 1 for Kyprianou.Ch07.regularVariationConvolutionStepLimsup
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T12:27:25.768268+00:00
-- url     : https://prove2.me/submissions/52f931d5-deb8-4161-8e0a-0cbb62276dc0

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_7f.hex_3d.Thm_Kyprianou_Ch07_convolutionPowerOne
import Theorems.hex_98.hex_86.Thm_Kyprianou_Ch07_convolutionPowerProbability
import Theorems.hex_23.hex_85.Thm_Kyprianou_Ch07_convolutionPowerTailRecursion
import Theorems.hex_d5.hex_e3.Thm_Kyprianou_Ch07_kestenFixedNUniformTailBound
import Theorems.hex_a5.hex_59.Thm_Kyprianou_Ch07_largeJumpNormalisedLawMassOne
import Theorems.hex_91.hex_ee.Thm_Kyprianou_Ch07_largeJumpNormalisedLawTailAboveOne
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha))
    (n : Nat) (hn : 2 ≤ n)
    (hConv : Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal /
          (((n : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)))
    (ε : Real) (hε : 0 < ε) :
    ∀ᶠ x : Real in atTop,
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal /
        (((n + 1 : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) ≤ 1 + ε := by
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) :=
    ⟨Kyprianou.Ch07.largeJumpNormalisedLawMassOne PiH hLargeFinite hLargePositive⟩
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) :=
    Kyprianou.Ch07.convolutionPowerProbability _ _
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) :=
    Kyprianou.Ch07.convolutionPowerProbability _ _
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 1) :=
    Kyprianou.Ch07.convolutionPowerProbability _ _
  have hPi_pos : ∀ x : Real, 0 < x → 0 < PiH (Set.Ioi x) :=
    fun x hx => (ENNReal.toReal_pos_iff.mp (hRegular.1 x hx)).1
  have hνone : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (1 : Real)) = 1 := by
    rw [Kyprianou.Ch07.largeJumpNormalisedLawTailAboveOne PiH 1 le_rfl]
    exact ENNReal.inv_mul_cancel (hPi_pos 1 one_pos).ne' hLargeFinite.ne
  have hνpos : ∀ x : Real, 0 < x → 0 < (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x) := by
    intro x hx
    by_cases h1 : (1 : Real) ≤ x
    · have h3 : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
        rw [Kyprianou.Ch07.largeJumpNormalisedLawTailAboveOne PiH x h1, ENNReal.toReal_mul]
        exact mul_pos
          (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hLargeFinite.ne)
            (ENNReal.inv_ne_top.mpr (hPi_pos 1 one_pos).ne'))
          (hRegular.1 x hx)
      exact (ENNReal.toReal_pos_iff.mp h3).1
    · have h1' : x < 1 := not_le.mp h1
      have hle : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (1 : Real)) ≤
          (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x) :=
        measure_mono (Set.Ioi_subset_Ioi h1'.le)
      rw [hνone] at hle
      exact lt_of_lt_of_le one_pos hle
  -- Kesten's uniform bound for this fixed n (platform donor).
  obtain ⟨C, hCpos, hC⟩ := Kyprianou.Ch07.kestenFixedNUniformTailBound
    (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) hνpos n hn hConv
  have hnR : (0 : Real) ≤ (n : Real) := Nat.cast_nonneg n
  have hTnC : ∀ x : Real, 0 < x →
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal
        ≤ C * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
    intro x hx
    have hFx : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal :=
      ENNReal.toReal_pos (hνpos x hx).ne' (measure_ne_top _ _)
    exact (div_le_iff₀ hFx).mp (hC x hx)
  -- Every convolution power has vanishing tail along natural levels.
  have hTall : ∀ k : Nat, Tendsto
      (fun j : Nat => ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) k)
        (Set.Ioi (j : Real))).toReal) atTop (nhds 0) := by
    intro k
    haveI : IsProbabilityMeasure (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) k) :=
      Kyprianou.Ch07.convolutionPowerProbability _ _
    have hanti : Antitone (fun j : Nat => Set.Ioi (j : Real)) :=
      fun a b hab => Set.Ioi_subset_Ioi (by exact_mod_cast hab)
    have hInter : ⋂ j : Nat, Set.Ioi (j : Real) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Set.mem_iInter] at hy
      have h := hy (⌊y⌋₊ + 1)
      simp only [Set.mem_Ioi] at h
      have h2 := Nat.lt_floor_add_one y
      push_cast at h
      linarith
    have h : Tendsto
        (fun j : Nat => (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) k) (Set.Ioi (j : Real)))
        atTop (nhds ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) k)
          (⋂ j : Nat, Set.Ioi (j : Real)))) :=
      MeasureTheory.tendsto_measure_iInter_atTop
        (μ := Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) k)
        (s := fun j : Nat => Set.Ioi (j : Real))
        (fun j => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rw [hInter, measure_empty] at h
    have h2 := (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).tendsto.comp h
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h2
  -- Regular variation transported from PiH's tail to ν's tail.
  have hcpos : (0 : Real) < ((PiH (Set.Ioi (1 : Real)))⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hLargeFinite.ne)
      (ENNReal.inv_ne_top.mpr (hPi_pos 1 one_pos).ne')
  have hscale : ∀ y : Real, 1 ≤ y → ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi y)).toReal
      = ((PiH (Set.Ioi (1 : Real)))⁻¹).toReal * (PiH (Set.Ioi y)).toReal := by
    intro y hy
    rw [Kyprianou.Ch07.largeJumpNormalisedLawTailAboveOne PiH y hy, ENNReal.toReal_mul]
  have hRV : ∀ lam : Real, 0 < lam → Tendsto
      (fun x : Real => ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (lam * x))).toReal /
        ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal)
      atTop (nhds (lam ^ (-alpha))) := by
    intro lam hlam
    have hP := hRegular.2 lam hlam
    apply Filter.Tendsto.congr' _ hP
    filter_upwards [eventually_ge_atTop (max 1 (1 / lam))] with x hx
    have hx1 : (1 : Real) ≤ x := le_trans (le_max_left _ _) hx
    have hlamx : (1 : Real) ≤ lam * x := by
      have hge : (1 / lam) ≤ x := le_trans (le_max_right _ _) hx
      have h2 : lam * (1 / lam) ≤ lam * x := mul_le_mul_of_nonneg_left hge hlam.le
      rwa [one_div, mul_inv_cancel₀ hlam.ne'] at h2
    rw [hscale x hx1, hscale (lam * x) hlamx, mul_div_mul_left _ _ hcpos.ne']
  -- Constants and the δ, λ₀ choices.
  set K2 : Real := (1 / 2 : Real) ^ (-alpha) + 1 with hK2def
  have hK2pos : 0 < K2 := by
    have h : (0 : Real) < (1 / 2 : Real) ^ (-alpha) :=
      Real.rpow_pos_of_pos (by norm_num) _
    linarith
  set D : Real := 3 + K2 + 5 * (n : Real) + 1 with hDdef
  have hDpos : 0 < D := by linarith [hK2pos, hnR]
  set δ : Real := min 1 (ε * ((n : Real) + 1) / D) with hδdef
  have hδpos : 0 < δ := by
    apply lt_min one_pos
    exact div_pos (mul_pos hε (by linarith [hnR])) hDpos
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδD : δ * D ≤ ε * ((n : Real) + 1) := by
    have h2 : δ ≤ ε * ((n : Real) + 1) / D := by
      rw [hδdef]; exact min_le_right _ _
    exact (le_div_iff₀ hDpos).mp h2
  set lam0 : Real := (1 + δ) ^ (-(1 / alpha)) with hlam0def
  have hlam0pos : 0 < lam0 := Real.rpow_pos_of_pos (by linarith [hδpos]) _
  have hlam0lt : lam0 < 1 := by
    have h1 : (1 : Real) < (1 + δ) ^ ((1 : Real) / alpha) :=
      Real.one_lt_rpow (by linarith [hδpos]) (one_div_pos.mpr hAlpha)
    rw [hlam0def, Real.rpow_neg (by linarith [hδpos] : (0 : Real) ≤ 1 + δ)]
    exact inv_lt_one_of_one_lt₀ h1
  have hlam0pow : lam0 ^ (-alpha) = 1 + δ := by
    rw [hlam0def, ← Real.rpow_mul (by linarith [hδpos] : (0 : Real) ≤ 1 + δ)]
    have e : (-(1 / alpha)) * (-alpha) = 1 := by
      rw [neg_mul_neg, one_div, inv_mul_cancel₀ hAlpha.ne']
    rw [e, Real.rpow_one]
  -- Eventual bounds from the three limits.
  obtain ⟨Xh, hXh⟩ := (Metric.tendsto_atTop.mp (hRV (1 / 2) (by norm_num))) 1 one_pos
  obtain ⟨Xl, hXl⟩ := (Metric.tendsto_atTop.mp (hRV lam0 hlam0pos)) δ hδpos
  obtain ⟨Nc, hNc⟩ := (Metric.tendsto_atTop.mp hConv) δ hδpos
  -- Choice of the splitting level A.
  obtain ⟨Kn, hKn⟩ := (Metric.tendsto_atTop.mp (hTall n)) δ hδpos
  obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp (hTall 1)) (δ / (C * K2))
    (div_pos hδpos (mul_pos hCpos hK2pos))
  set A : Real := max ((max Kn K1 : Nat) : Real) 1 with hAdef
  have hA1 : (1 : Real) ≤ A := le_max_right _ _
  have hAKn : (Kn : Real) ≤ A :=
    le_trans (by exact_mod_cast Nat.le_max_left Kn K1) (le_max_left _ _)
  have hAK1 : (K1 : Real) ≤ A :=
    le_trans (by exact_mod_cast Nat.le_max_right Kn K1) (le_max_left _ _)
  have hTA : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal < δ := by
    have hdist := hKn Kn le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        (Set.Ioi (Kn : Real))).toReal < δ := (abs_lt.mp hdist).2
    have hmono : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal
        ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (Kn : Real))).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
        (measure_mono (Set.Ioi_subset_Ioi hAKn))
    exact lt_of_le_of_lt hmono hlt
  have hFA : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)).toReal < δ / (C * K2) := by
    have e : ∀ y : Real, ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi y)).toReal
        = ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 1) (Set.Ioi y)).toReal := by
      intro y; rw [Kyprianou.Ch07.convolutionPowerOne]
    have hdist := hK1 K1 le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 1)
        (Set.Ioi (K1 : Real))).toReal < δ / (C * K2) := (abs_lt.mp hdist).2
    have hmono : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 1) (Set.Ioi A)).toReal
        ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) 1) (Set.Ioi (K1 : Real))).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
        (measure_mono (Set.Ioi_subset_Ioi hAK1))
    rw [e A]
    exact lt_of_le_of_lt hmono hlt
  -- The main estimate.
  have hmain : ∀ x : Real,
      max (max (max (max (2 * A) Xh) Xl) (Nc + A)) (A / (1 - lam0)) ≤ x →
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal
        ≤ ((1 + 2 * δ) + K2 * δ + δ + (1 + δ) * (n : Real) * (1 + 2 * δ))
          * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
    intro x hx
    have hxLam : A / (1 - lam0) ≤ x := le_trans (le_max_right _ _) hx
    have hxM : max (max (max (2 * A) Xh) Xl) (Nc + A) ≤ x := le_trans (le_max_left _ _) hx
    have hxNc : Nc + A ≤ x := le_trans (le_max_right _ _) hxM
    have hxM2 : max (max (2 * A) Xh) Xl ≤ x := le_trans (le_max_left _ _) hxM
    have hxXl : Xl ≤ x := le_trans (le_max_right _ _) hxM2
    have hxM3 : max (2 * A) Xh ≤ x := le_trans (le_max_left _ _) hxM2
    have hx2A : 2 * A ≤ x := le_trans (le_max_left _ _) hxM3
    have hxXh : Xh ≤ x := le_trans (le_max_right _ _) hxM3
    have hxpos : (0 : Real) < x := by linarith [hA1]
    have hFx : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal :=
      ENNReal.toReal_pos (hνpos x hxpos).ne' (measure_ne_top _ _)
    -- Ratio bound at 1/2.
    have hFhalf : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))).toReal
        ≤ K2 * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      have h := hXh x hxXh
      rw [show (1 / 2 : Real) * x = x / 2 by ring] at h
      rw [Real.dist_eq] at h
      have hlt : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))).toReal /
            ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
          < (1 / 2 : Real) ^ (-alpha) + 1 := by
        have h2 := (abs_lt.mp h).2
        linarith
      rw [← hK2def] at hlt
      exact le_of_lt ((div_lt_iff₀ hFx).mp hlt)
    -- Ratio bound at lam0, transferred to the point x - A.
    have hFlam : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (lam0 * x))).toReal
        ≤ (1 + 2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      have h := hXl x hxXl
      rw [Real.dist_eq] at h
      have hlt : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (lam0 * x))).toReal /
            ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
          < lam0 ^ (-alpha) + δ := by
        have h2 := (abs_lt.mp h).2
        linarith
      rw [hlam0pow] at hlt
      have h3 : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (lam0 * x))).toReal /
            ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal < (1 + δ) + δ :=
        hlt
      have h4 : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (lam0 * x))).toReal
          < ((1 + δ) + δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal :=
        (div_lt_iff₀ hFx).mp h3
      have e : (1 + δ) + δ = 1 + 2 * δ := by ring
      rw [e] at h4
      exact h4.le
    have hFxA : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal
        ≤ (1 + 2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      have hle1 : A ≤ x * (1 - lam0) := (div_le_iff₀ (sub_pos.mpr hlam0lt)).mp hxLam
      have hle2 : lam0 * x ≤ x - A := by linarith
      have hmono : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal
          ≤ ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (lam0 * x))).toReal :=
        (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
          (measure_mono (Set.Ioi_subset_Ioi hle2))
      exact le_trans hmono hFlam
    -- The induction hypothesis at the shifted point x - A.
    have hTnA : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A))).toReal
        ≤ (1 + δ) * (((n : Nat) : Real)
          * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal) := by
      have h := hNc (x - A) (by linarith)
      rw [Real.dist_eq] at h
      have hFxApos : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal :=
        ENNReal.toReal_pos (hνpos (x - A) (by linarith [hA1])).ne' (measure_ne_top _ _)
      have hpos : (0 : Real) < ((n : Nat) : Real)
          * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal :=
        mul_pos (by exact_mod_cast (by omega : 0 < n)) hFxApos
      have hlt : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A))).toReal /
            (((n : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal)
          < 1 + δ := by
        have h2 := (abs_lt.mp h).2
        linarith
      exact le_of_lt ((div_lt_iff₀ hpos).mp hlt)
    -- Region decomposition of the recursion integral.
    have hrec := Kyprianou.Ch07.convolutionPowerTailRecursion (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n x
    have hpart : ∫⁻ a, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
          ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        = ((∫⁻ a in Set.Iic A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
              ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
            + ∫⁻ a in Set.Ioc A (x / 2), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
              ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n))
            + ∫⁻ a in Set.Ioc (x / 2) (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
              ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n))
          + ∫⁻ a in Set.Ioi (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
              ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
      have s1 : Set.univ = Set.Iic (x - A) ∪ Set.Ioi (x - A) := (Set.Iic_union_Ioi).symm
      have s2 : Set.Iic (x - A) = Set.Iic (x / 2) ∪ Set.Ioc (x / 2) (x - A) :=
        (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
      have s3 : Set.Iic (x / 2) = Set.Iic A ∪ Set.Ioc A (x / 2) :=
        (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm
      have e0 : (∫⁻ a, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n))
          = ∫⁻ a in Set.univ, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
        rw [Measure.restrict_univ]
      rw [e0, s1,
        lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr (by
          intro a ha1 ha2
          simp only [Set.mem_Iic] at ha1
          simp only [Set.mem_Ioi] at ha2
          linarith)),
        s2,
        lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr (by
          intro a ha1 ha2
          simp only [Set.mem_Iic] at ha1
          simp only [Set.mem_Ioc] at ha2
          linarith)),
        s3,
        lintegral_union measurableSet_Ioc (Set.disjoint_left.mpr (by
          intro a ha1 ha2
          simp only [Set.mem_Iic] at ha1
          simp only [Set.mem_Ioc] at ha2
          linarith))]
    -- Region bounds in ℝ≥0∞.
    have hb1 : ∫⁻ a in Set.Iic A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
          ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A)) := by
      have h1 : ∫⁻ a in Set.Iic A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          ≤ ∫⁻ a in Set.Iic A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with a ha
        simp only [Set.mem_Iic] at ha
        exact measure_mono (Set.Ioi_subset_Ioi (by linarith))
      rw [setLIntegral_const] at h1
      have h2 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))
            * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Iic A)
          ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A)) := by
        calc (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))
              * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Iic A)
            ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A)) * 1 :=
              mul_le_mul le_rfl prob_le_one bot_le bot_le
          _ = (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A)) := mul_one _
      exact le_trans h1 h2
    have hb2 : ∫⁻ a in Set.Ioc A (x / 2), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
          ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))
          * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A) := by
      have h1 : ∫⁻ a in Set.Ioc A (x / 2), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          ≤ ∫⁻ a in Set.Ioc A (x / 2), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        simp only [Set.mem_Ioc] at ha
        exact measure_mono (Set.Ioi_subset_Ioi (by linarith [ha.2]))
      rw [setLIntegral_const] at h1
      exact le_trans h1 (mul_le_mul le_rfl
        (measure_mono (fun y hy => hy.1)) bot_le bot_le)
    have hb3 : ∫⁻ a in Set.Ioc (x / 2) (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
          ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)
          * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2)) := by
      have h1 : ∫⁻ a in Set.Ioc (x / 2) (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          ≤ ∫⁻ a in Set.Ioc (x / 2) (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
        simp only [Set.mem_Ioc] at ha
        exact measure_mono (Set.Ioi_subset_Ioi (by linarith [ha.2]))
      rw [setLIntegral_const] at h1
      exact le_trans h1 (mul_le_mul le_rfl
        (measure_mono (fun y hy => hy.1)) bot_le bot_le)
    have hb4 : ∫⁻ a in Set.Ioi (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
          ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        ≤ (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A)) := by
      have h1 : ∫⁻ a in Set.Ioi (x - A), (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          ≤ ∫⁻ a in Set.Ioi (x - A), (1 : ℝ≥0∞)
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
        exact prob_le_one
      rwa [setLIntegral_const, one_mul] at h1
    have hcomb : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)
        ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))
          + (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))
            * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)
          + (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)
            * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2))
          + (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A)) := by
      rw [hrec, hpart]
      exact add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4
    -- Push to ℝ.
    have hfin1 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A)) ≠ ⊤ := measure_ne_top _ _
    have hfin2 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))
          * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans (mul_le_mul prob_le_one prob_le_one bot_le bot_le) (by rw [mul_one]))
    have hfin3 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)
          * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_trans (mul_le_mul prob_le_one prob_le_one bot_le bot_le) (by rw [mul_one]))
    have hfin4 : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A)) ≠ ⊤ :=
      measure_ne_top _ _
    have hfinL : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))
          + (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))
            * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)
          + (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)
            * (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2))
          + (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A)) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩, hfin4⟩
    have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfinL).mpr hcomb
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩, hfin3⟩) hfin4,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hfin3,
      ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    -- Real-side region bounds, each as a coefficient times F̄(x).
    have g2 : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))).toReal
          * ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal
        ≤ (K2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      calc ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x / 2))).toReal
            * ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal
          ≤ (K2 * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) * δ :=
            mul_le_mul hFhalf hTA.le ENNReal.toReal_nonneg
              (mul_nonneg hK2pos.le ENNReal.toReal_nonneg)
        _ = (K2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by ring
    have g3 : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)).toReal
          * ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2))).toReal
        ≤ δ * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      have hTn2 : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2))).toReal
          ≤ C * (K2 * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) :=
        le_trans (hTnC (x / 2) (by linarith))
          (mul_le_mul_of_nonneg_left hFhalf hCpos.le)
      calc ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi A)).toReal
            * ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x / 2))).toReal
          ≤ (δ / (C * K2)) * (C * (K2 * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal)) :=
            mul_le_mul hFA.le hTn2 ENNReal.toReal_nonneg
              (div_nonneg hδpos.le (mul_nonneg hCpos.le hK2pos.le))
        _ = δ * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
            have hCK : C * K2 ≠ 0 := mul_ne_zero hCpos.ne' hK2pos.ne'
            field_simp
    have g4 : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A))).toReal
        ≤ ((1 + δ) * (n : Real) * (1 + 2 * δ))
          * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      calc ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (x - A))).toReal
          ≤ (1 + δ) * (((n : Nat) : Real)
            * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - A))).toReal) := hTnA
        _ ≤ (1 + δ) * (((n : Nat) : Real)
            * ((1 + 2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hFxA (by exact_mod_cast hnR)) (by linarith [hδpos])
        _ = ((1 + δ) * (n : Real) * (1 + 2 * δ))
            * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
            push_cast; ring
    have hB : ((1 + 2 * δ) + K2 * δ + δ + (1 + δ) * (n : Real) * (1 + 2 * δ))
          * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
        = (1 + 2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
          + (K2 * δ) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
          + δ * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
          + ((1 + δ) * (n : Real) * (1 + 2 * δ))
            * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by ring
    rw [hB]
    linarith [h, hFxA, g2, g3, g4]
  -- Final assembly: the coefficient bound.
  have hBnd : (1 + 2 * δ) + K2 * δ + δ + (1 + δ) * (n : Real) * (1 + 2 * δ)
      ≤ (1 + ε) * ((n : Real) + 1) := by
    have e2 : (n : Real) * δ ≤ (n : Real) := by
      have h := mul_le_mul_of_nonneg_left hδ1 hnR
      simpa using h
    calc (1 + 2 * δ) + K2 * δ + δ + (1 + δ) * (n : Real) * (1 + 2 * δ)
        = ((n : Real) + 1) + δ * (3 + K2 + 3 * (n : Real) + 2 * (n : Real) * δ) := by ring
      _ ≤ ((n : Real) + 1) + δ * (3 + K2 + 5 * (n : Real)) := by
          have m1 : δ * (3 + K2 + 3 * (n : Real) + 2 * (n : Real) * δ)
              ≤ δ * (3 + K2 + 5 * (n : Real)) :=
            mul_le_mul_of_nonneg_left (by linarith [e2]) hδpos.le
          linarith
      _ ≤ ((n : Real) + 1) + δ * D := by
          have m2 : δ * (3 + K2 + 5 * (n : Real)) ≤ δ * D :=
            mul_le_mul_of_nonneg_left (by linarith [hDdef, hK2pos]) hδpos.le
          linarith
      _ ≤ ((n : Real) + 1) + ε * ((n : Real) + 1) := by linarith [hδD]
      _ = (1 + ε) * ((n : Real) + 1) := by ring
  filter_upwards [eventually_ge_atTop
    (max (max (max (max (2 * A) Xh) Xl) (Nc + A)) (A / (1 - lam0)))] with x hx
  have hxpos : (0 : Real) < x := by
    have h1 : (1 : Real) ≤ A := hA1
    have h2 : 2 * A ≤ x := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hx
    linarith
  have hFx : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal :=
    ENNReal.toReal_pos (hνpos x hxpos).ne' (measure_ne_top _ _)
  have hcast : (((n + 1 : Nat) : Real)) = (n : Real) + 1 := by push_cast; ring
  have hpos : (0 : Real) < (((n + 1 : Nat) : Real))
      * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
    rw [hcast]; exact mul_pos (by linarith [hnR]) hFx
  apply (div_le_iff₀ hpos).mpr
  have hfin : ((1 + 2 * δ) + K2 * δ + δ + (1 + δ) * (n : Real) * (1 + 2 * δ))
        * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
      ≤ (1 + ε) * ((((n + 1 : Nat) : Real))
        * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) := by
    have h := mul_le_mul_of_nonneg_right hBnd hFx.le
    have h2 : (1 + ε) * (((n : Real) + 1) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal)
        = ((1 + ε) * ((n : Real) + 1)) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
      ring
    rw [hcast, h2]
    exact h
  exact le_trans (hmain x hx) hfin
