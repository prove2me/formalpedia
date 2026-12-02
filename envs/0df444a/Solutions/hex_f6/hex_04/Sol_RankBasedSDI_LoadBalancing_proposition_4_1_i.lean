-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.proposition_4_1_i
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:50:13.61442+00:00
-- url     : https://prove2.me/submissions/f208cbf3-a94b-4a4c-a6b6-6291097add7a

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_80.hex_bf.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_iii
import Theorems.hex_20.hex_7f.Thm_RankBasedSDI_LoadBalancing_lemma_4_4_ii_ctight
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_prop41i
open RankBasedSDI.LoadBalancing

/-- A càdlàg path, frozen at its value at time zero for negative times, is Borel measurable. -/
theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

/-- `P̂^{#,n}ᵢ` is `λ₀`-Lipschitz on `[0, ∞)`. -/
theorem phatSharp_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (i : Fin N) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |PhatSharp H n ω u i - PhatSharp H n ω s i| ≤ H.lam0 * |u - s| := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hb
    have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
      Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
    have h1 : IntegrableOn q' (Set.uIcc a b) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _
    have h2 : IntegrableOn q (Set.uIcc a b) := by
      refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
      simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
    exact h2.intervalIntegrable
  have e : PhatSharp H n ω u i - PhatSharp H n ω s i = H.lam0 * ∫ x in s..u, q x := by
    simp only [PhatSharp]
    rw [← mul_sub]
    congr 1
    exact intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)
  rw [e, abs_mul, abs_of_pos H.lam0_pos]
  refine mul_le_mul_of_nonneg_left ?_ H.lam0_pos.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this

theorem phatSharp_ctight {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    IsCTight S.P (PhatSharp H) := by
  set c : ℝ := H.lam0 with hc
  have hc0 : 0 < c := H.lam0_pos
  have hP0 : ∀ n ω i, PhatSharp H n ω 0 i = 0 := by
    intro n ω i; simp [PhatSharp]
  have hinc : ∀ n ω (u s : ℝ), 0 ≤ u → 0 ≤ s →
      ∑ i, |PhatSharp H n ω u i - PhatSharp H n ω s i| ≤ N * c * |u - s| := by
    intro n ω u s hu hs
    calc ∑ i, |PhatSharp H n ω u i - PhatSharp H n ω s i| ≤ ∑ _i : Fin N, c * |u - s| :=
          Finset.sum_le_sum fun i _ => phatSharp_lip H n ω i s u hs hu
      _ = N * c * |u - s| := by simp; ring
  constructor
  · intro t ht η hη
    refine ⟨N * c * t, Filter.Eventually.of_forall fun n => ?_⟩
    have : {ω | ENNReal.ofReal (N * c * t) < supDist (PhatSharp H n ω) (fun _ _ => 0) t} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
      have h := hinc n ω s 0 hs.1 le_rfl
      simp only [hP0, sub_zero] at h ⊢
      rw [abs_of_nonneg hs.1] at h
      calc ∑ i, |PhatSharp H n ω s i| ≤ N * c * s := h
        _ ≤ N * c * t := by
          have : (0 : ℝ) ≤ N * c := by positivity
          nlinarith [hs.2]
    rw [this, measure_empty]
    exact zero_le'
  · intro t ht ε hε η hη
    refine ⟨ε / (N * c + 1), by positivity, Filter.Eventually.of_forall fun n => ?_⟩
    have : {ω | ENNReal.ofReal ε < modulus (PhatSharp H n ω) t (ε / (N * c + 1))} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hu, hs, hus⟩ := h
      refine (hinc n ω u s hu.1 hs.1).trans ?_
      have hNc : (0 : ℝ) ≤ N * c := by positivity
      calc (N : ℝ) * c * |u - s| ≤ N * c * (ε / (N * c + 1)) :=
            mul_le_mul_of_nonneg_left hus hNc
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    rw [this, measure_empty]
    exact zero_le'

theorem modulus_mono {m : ℕ} (f : ℝ → Fin m → ℝ) (t : ℝ) {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) :
    modulus f t δ₁ ≤ modulus f t δ₂ := by
  unfold modulus
  exact iSup_mono fun u => iSup_mono fun s => iSup_le fun hh =>
    le_iSup_of_le (⟨hh.1, hh.2.1, hh.2.2.trans h⟩ : u ∈ Set.Icc 0 t ∧ s ∈ Set.Icc 0 t ∧ |u - s| ≤ δ₂) le_rfl

/-- C-tightness transfers along a pathwise domination by a constant multiple. -/
theorem ctight_of_dom {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m' : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m' → ℝ) (c : ℕ) (hc : 0 < c)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤ c * supDist (U n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ c * modulus (U n ω) t δ)
    (hU : IsCTight P U) : IsCTight P Z := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top c
  constructor
  · intro t ht η hη
    obtain ⟨K, hK⟩ := hU.1 t ht η hη
    refine ⟨c * max K 0, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have h1 := (hω t ht 1 one_pos).1
    have hlt' : ENNReal.ofReal (c * max K 0) < supDist (Z n ω) (fun _ _ => 0) t := hlt
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg c), ENNReal.ofReal_natCast] at hlt'
    have h2 := lt_of_lt_of_le hlt' h1
    rw [ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    show ENNReal.ofReal K < supDist (U n ω) (fun _ _ => 0) t
    calc ENNReal.ofReal K ≤ ENNReal.ofReal (max K 0) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
      _ < _ := h2
  · intro t ht ε hε η hη
    obtain ⟨δ, hδ, hK⟩ := hU.2 t ht (ε / c) (by positivity) η hη
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hK] with n hn
    refine le_trans (measure_mono_ae ?_) hn
    filter_upwards [hdom n] with ω hω
    intro hlt
    have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t δ := hlt
    have h1 := (hω t ht δ hδ).2
    have h2 := lt_of_lt_of_le hlt' h1
    have e : ENNReal.ofReal ε = c * ENNReal.ofReal (ε / c) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg c)]
      congr 1
      have : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
      field_simp
    rw [e, ENNReal.mul_lt_mul_iff_right hc0 hct] at h2
    exact h2

/-- C-tightness is preserved under pathwise domination by a sum. -/
theorem ctight_of_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m m1 m2 : ℕ}
    (Z : ℕ → Ω → ℝ → Fin m → ℝ) (U : ℕ → Ω → ℝ → Fin m1 → ℝ) (V : ℕ → Ω → ℝ → Fin m2 → ℝ)
    (hdom : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ δ : ℝ, 0 < δ →
      supDist (Z n ω) (fun _ _ => 0) t ≤
        supDist (U n ω) (fun _ _ => 0) t + supDist (V n ω) (fun _ _ => 0) t ∧
      modulus (Z n ω) t δ ≤ modulus (U n ω) t δ + modulus (V n ω) t δ)
    (hU : IsCTight P U) (hV : IsCTight P V) : IsCTight P Z := by
  have hhalf : ∀ x : ℝ, 0 < x → ENNReal.ofReal (x / 2) + ENNReal.ofReal (x / 2) = ENNReal.ofReal x := by
    intro x hx
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  constructor
  · intro t ht η hη
    obtain ⟨K1, hK1⟩ := hU.1 t ht (η / 2) (by positivity)
    obtain ⟨K2, hK2⟩ := hV.1 t ht (η / 2) (by positivity)
    refine ⟨max K1 0 + max K2 0, ?_⟩
    filter_upwards [hK1, hK2] with n h1 h2
    calc P {ω | ENNReal.ofReal (max K1 0 + max K2 0) < supDist (Z n ω) (fun _ _ => 0) t}
        ≤ P ({ω | ENNReal.ofReal K1 < supDist (U n ω) (fun _ _ => 0) t} ∪
            {ω | ENNReal.ofReal K2 < supDist (V n ω) (fun _ _ => 0) t}) := by
          refine measure_mono_ae ?_
          filter_upwards [hdom n] with ω hω
          intro hlt
          have hlt' : ENNReal.ofReal (max K1 0 + max K2 0) < supDist (Z n ω) (fun _ _ => 0) t :=
            hlt
          by_contra hcon
          change ¬ (_ ∨ _) at hcon
          simp only [not_or] at hcon
          have hc1 : supDist (U n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K1 := not_lt.1 hcon.1
          have hc2 : supDist (V n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal K2 := not_lt.1 hcon.2
          have h3 : supDist (Z n ω) (fun _ _ => 0) t ≤ ENNReal.ofReal (max K1 0 + max K2 0) := by
            rw [ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
            refine (hω t ht 1 one_pos).1.trans (add_le_add (hc1.trans ?_) (hc2.trans ?_))
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
            · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
          exact absurd hlt' (not_lt.2 h3)
      _ ≤ P {ω | ENNReal.ofReal K1 < supDist (U n ω) (fun _ _ => 0) t} +
            P {ω | ENNReal.ofReal K2 < supDist (V n ω) (fun _ _ => 0) t} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal η := hhalf η hη
  · intro t ht ε hε η hη
    obtain ⟨δ1, hδ1, hK1⟩ := hU.2 t ht (ε / 2) (by positivity) (η / 2) (by positivity)
    obtain ⟨δ2, hδ2, hK2⟩ := hV.2 t ht (ε / 2) (by positivity) (η / 2) (by positivity)
    refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
    filter_upwards [hK1, hK2] with n h1 h2
    calc P {ω | ENNReal.ofReal ε < modulus (Z n ω) t (min δ1 δ2)}
        ≤ P ({ω | ENNReal.ofReal (ε / 2) < modulus (U n ω) t δ1} ∪
            {ω | ENNReal.ofReal (ε / 2) < modulus (V n ω) t δ2}) := by
          refine measure_mono_ae ?_
          filter_upwards [hdom n] with ω hω
          intro hlt
          have hlt' : ENNReal.ofReal ε < modulus (Z n ω) t (min δ1 δ2) := hlt
          by_contra hcon
          change ¬ (_ ∨ _) at hcon
          simp only [not_or] at hcon
          have hc1 : modulus (U n ω) t δ1 ≤ ENNReal.ofReal (ε / 2) := not_lt.1 hcon.1
          have hc2 : modulus (V n ω) t δ2 ≤ ENNReal.ofReal (ε / 2) := not_lt.1 hcon.2
          have h3 : modulus (Z n ω) t (min δ1 δ2) ≤ ENNReal.ofReal ε := by
            rw [← hhalf ε hε]
            refine (hω t ht _ (lt_min hδ1 hδ2)).2.trans (add_le_add ?_ ?_)
            · exact (modulus_mono _ t (min_le_left _ _)).trans hc1
            · exact (modulus_mono _ t (min_le_right _ _)).trans hc2
          exact absurd hlt' (not_lt.2 h3)
      _ ≤ P {ω | ENNReal.ofReal (ε / 2) < modulus (U n ω) t δ1} +
            P {ω | ENNReal.ofReal (ε / 2) < modulus (V n ω) t δ2} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal η := hhalf η hη

/-- Appending two C-tight sequences gives a C-tight sequence. -/
theorem ctight_append {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m1 m2 : ℕ}
    (U : ℕ → Ω → ℝ → Fin m1 → ℝ) (V : ℕ → Ω → ℝ → Fin m2 → ℝ)
    (hU : IsCTight P U) (hV : IsCTight P V) :
    IsCTight P (fun n ω t => Fin.append (U n ω t) (V n ω t)) := by
  refine ctight_of_add P _ U V (fun n => Filter.Eventually.of_forall fun ω t ht δ hδ => ?_) hU hV
  have hsum : ∀ (f g : Fin m1 → ℝ) (f' g' : Fin m2 → ℝ),
      ∑ i, |Fin.append f f' i - Fin.append g g' i| = ∑ i, |f i - g i| + ∑ i, |f' i - g' i| := by
    intro f g f' g'
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  constructor
  · unfold supDist
    refine iSup₂_le fun s hs => ?_
    have e := hsum (U n ω s) (fun _ => 0) (V n ω s) (fun _ => 0)
    have h0 : (Fin.append (fun _ : Fin m1 => (0 : ℝ)) (fun _ : Fin m2 => (0 : ℝ))) =
        fun _ => (0 : ℝ) := by
      funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    rw [h0] at e
    simp only at e ⊢
    rw [e, ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact add_le_add (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
        ENNReal.ofReal (∑ j, |U n ω r j - 0|)) s hs le_rfl)
      (le_iSup₂_of_le (f := fun r (_ : r ∈ Set.Icc 0 t) =>
        ENNReal.ofReal (∑ j, |V n ω r j - 0|)) s hs le_rfl)
  · conv_lhs => unfold modulus
    refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ?_
    rw [hsum, ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => abs_nonneg _)
      (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    refine add_le_add ?_ ?_
    · unfold modulus; exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))
    · unfold modulus; exact le_iSup_of_le u (le_iSup_of_le s (le_iSup_of_le h le_rfl))

end Aux_RankBasedSDI_prop41i

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_prop41i in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (μ₀ : ProbabilityMeasure (Fin N → ℝ))
    (hIC : IC0 S μ₀) :
    IsCTight S.P (fun n ω t => Fin.append (Fin.append (Fin.append (Fin.append
      (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t)) (PhatSharp H n ω t)) := by
  obtain ⟨_, hL, hX, _⟩ := lemma_4_4_iii S H μ₀ hIC
  obtain ⟨hE, hS⟩ := lemma_4_4_ii_ctight S H
  exact ctight_append S.P _ _ (ctight_append S.P _ _ (ctight_append S.P _ _
    (ctight_append S.P _ _ hX hL) hE) hS) (phatSharp_ctight S H)
