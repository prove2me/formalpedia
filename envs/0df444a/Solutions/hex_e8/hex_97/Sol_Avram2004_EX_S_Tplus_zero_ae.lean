-- Prove2me | solution 1 for Avram2004.EX.S_Tplus_zero_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:06.322493+00:00
-- url     : https://prove2.me/submissions/460f9948-5e53-4cdd-9374-d33751c63e40

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.INFRA

open Avram2004.Markov92562e40

lemma iInf_coe_of_nonempty (S : Set ℝ≥0) (hS : S.Nonempty) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
  rw [← sInf_image, WithTop.coe_sInf' hS (OrderBot.bddBelow S)]

lemma iInf_coe_of_empty (S : Set ℝ≥0) (hS : S = ∅) :
    (⨅ t ∈ S, (t : WithTop ℝ≥0)) = ⊤ := by
  rw [← sInf_image, hS]; simp

lemma of_iInf_coe_eq (S : Set ℝ≥0) (t₀ : ℝ≥0)
    (h : (⨅ t ∈ S, (t : WithTop ℝ≥0)) = (t₀ : WithTop ℝ≥0)) : S.Nonempty ∧ t₀ = sInf S := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [iInf_coe_of_empty S hS] at h; exact absurd h WithTop.top_ne_coe
  · refine ⟨hS, ?_⟩
    rw [iInf_coe_of_nonempty S hS] at h
    exact (WithTop.coe_injective h).symm

lemma le_at_sInf (f : ℝ≥0 → ℝ) (hrc : ∀ t, ContinuousWithinAt f (Set.Ici t) t) (a : ℝ)
    (S : Set ℝ≥0) (hS : S.Nonempty) (hsub : ∀ t ∈ S, f t ≤ a) : f (sInf S) ≤ a := by
  by_contra h
  push Not at h
  have hev : ∀ᶠ t in 𝓝[≥] (sInf S), a < f t := (hrc _).eventually (lt_mem_nhds h)
  obtain ⟨u, hu, hsub'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  have hut : u ≤ sInf S := by
    apply le_csInf hS
    intro x hx
    by_contra hxu
    push Not at hxu
    have hx1 : sInf S ≤ x := csInf_le (OrderBot.bddBelow S) hx
    exact absurd (hsub x hx) (not_le.mpr (hsub' ⟨hx1, hxu⟩))
  exact absurd hu (not_lt.mpr hut)

theorem S_Tminus_le_pf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (x a : ℝ) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tminus x X a ω = (t : WithTop ℝ≥0)) : x + X t ω ≤ a := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  exact le_at_sInf (fun r => x + X r ω)
    (fun r => continuousWithinAt_const.add (hX.right_continuous ω r)) a _ hne (fun s hs => hs.2)

theorem S_Tplus_creep_pf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) {x b : ℝ} (hxb : x < b) (ω : Ω) (t : ℝ≥0)
    (ht : Exit.Tplus x X b ω = (t : WithTop ℝ≥0)) : x + X t ω = b := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  set S := {t : ℝ≥0 | 0 < t ∧ b ≤ x + X t ω}
  have hge : b ≤ x + X (sInf S) ω := by
    have := le_at_sInf (fun r => -(x + X r ω))
      (fun r => (continuousWithinAt_const.add (hX.right_continuous ω r)).neg) (-b) S hne
      (fun s hs => by simp only [neg_le_neg_iff]; exact hs.2)
    simpa using this
  have hpos : 0 < sInf S := by
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ sInf S) with h | h
    · rw [← h, hX.start_zero] at hge; linarith
    · exact h
  have hbefore : ∀ s, s < sInf S → x + X s ω < b := by
    intro s hs
    rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ s) with h | h
    · rw [← h, hX.start_zero]; linarith
    · by_contra hc
      push Not at hc
      exact absurd (csInf_le (OrderBot.bddBelow S) ⟨h, hc⟩) (not_le.mpr hs)
  obtain ⟨l, hl⟩ := hX.left_limits ω _ hpos
  have : (𝓝[<] (sInf S)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have hlim : Function.leftLim (fun r => X r ω) (sInf S) = l := leftLim_eq_of_tendsto hl
  have hla : x + l ≤ b := by
    have : Tendsto (fun r => x + X r ω) (𝓝[<] (sInf S)) (𝓝 (x + l)) := hl.const_add x
    exact le_of_tendsto this (eventually_nhdsWithin_of_forall fun s hs => (hbefore s hs).le)
  have := hX.no_positive_jumps ω _ hpos
  rw [hlim] at this
  linarith

lemma discount_top (q : ℝ) : Exit.discount q ⊤ = 0 := rfl

lemma discount_coe (q : ℝ) (t : ℝ≥0) : Exit.discount q (t : WithTop ℝ≥0) = Real.exp (-q * (t : ℝ)) :=
  rfl

lemma discount_nonneg (q : ℝ) (T : WithTop ℝ≥0) : 0 ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top]
  | coe t => rw [discount_coe]; exact (Real.exp_pos _).le

lemma discount_le_one {q : ℝ} (hq : 0 ≤ q) (T : WithTop ℝ≥0) : Exit.discount q T ≤ 1 := by
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top]; norm_num
  | coe t =>
    rw [discount_coe, Real.exp_le_one_iff]
    have := mul_nonneg hq (NNReal.coe_nonneg t)
    linarith

lemma discount_ge_of_le {q : ℝ} (hq : 0 ≤ q) {T : WithTop ℝ≥0} {s : ℝ≥0}
    (h : T ≤ (s : WithTop ℝ≥0)) : Real.exp (-(q * (s : ℝ))) ≤ Exit.discount q T := by
  induction T using WithTop.recTopCoe with
  | top => exact absurd h (not_le.mpr (WithTop.coe_lt_top s))
  | coe t =>
    rw [discount_coe, Real.exp_le_exp]
    have hts : (t : ℝ) ≤ s := by exact_mod_cast WithTop.coe_le_coe.mp h
    nlinarith

lemma Tplus_le_pass {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) (x b c : ℝ)
    (hc0 : 0 ≤ c) (hbc : b ≤ x + c) (ω : Ω) (hex : ∃ t, c < X t ω) :
    Exit.Tplus x X b ω ≤ ((Markov92562e40.pass X c ω : ℝ≥0) : WithTop ℝ≥0) := by
  unfold Exit.Tplus Markov92562e40.pass
  have hne : {t | c < X t ω}.Nonempty := hex
  rw [← iInf_coe_of_nonempty _ hne]
  refine biInf_mono fun t (ht : c < X t ω) => ?_
  refine ⟨?_, by linarith⟩
  rcases eq_or_lt_of_le (zero_le : (0:ℝ≥0) ≤ t) with h | h
  · rw [← h, hX0] at ht; linarith
  · exact h

lemma pass_le_of_Tplus {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (x b c' : ℝ) (hc : c' < b - x) (ω : Ω)
    (t : ℝ≥0) (ht : Exit.Tplus x X b ω = (t : WithTop ℝ≥0)) :
    (∃ s, c' < X s ω) ∧ Markov92562e40.pass X c' ω ≤ t := by
  obtain ⟨hne, rfl⟩ := of_iInf_coe_eq _ t ht
  have hsub : {s : ℝ≥0 | 0 < s ∧ b ≤ x + X s ω} ⊆ {s | c' < X s ω} := fun s hs => by
    have := hs.2
    show c' < X s ω
    linarith
  obtain ⟨s0, hs0⟩ := hne
  exact ⟨⟨s0, hsub hs0⟩, csInf_le_csInf (OrderBot.bddBelow _) ⟨s0, hs0⟩ hsub⟩

noncomputable def GG {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) : ℝ≥0∞ :=
  {ω | ∃ t, c < X t ω}.indicator (expPass X q c) ω

lemma measurable_GG {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : Shared.IsSNLevy P X) (q c : ℝ) : Measurable (GG X q c) :=
  (measurable_expPass hX q c).indicator (measurableSet_exceeds hX c)

lemma GG_lt_top {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (q c : ℝ) (ω : Ω) : GG X q c ω < ⊤ := by
  unfold GG Set.indicator
  split_ifs
  · exact ENNReal.ofReal_lt_top
  · exact ENNReal.zero_lt_top

lemma lintegral_GG {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 ≤ q) {c : ℝ} (hc : 0 < c) :
    ∫⁻ ω, GG X q c ω ∂P = ENNReal.ofReal (Real.exp (-(kap P X q * c))) := by
  unfold GG
  rw [lintegral_indicator (measurableSet_exceeds hX.isSNLevy c), laplace_rpow 𝓕 P X hX hq hc,
    laplace_eq_kap 𝓕 P X hX hq, ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hc.le,
    ← Real.exp_mul]
  congr 2
  ring

lemma GG_le_Tplus {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} (hX0 : ∀ ω, X 0 ω = 0) {q : ℝ} (hq : 0 ≤ q)
    (x b c : ℝ) (hc0 : 0 ≤ c) (hbc : b ≤ x + c) (ω : Ω) :
    GG X q c ω ≤ ENNReal.ofReal (Exit.discount q (Exit.Tplus x X b ω)) := by
  unfold GG
  by_cases hex : ∃ t, c < X t ω
  · rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ t, c < X t ω} from hex)]
    exact ENNReal.ofReal_le_ofReal
      (discount_ge_of_le hq (Tplus_le_pass hX0 x b c hc0 hbc ω hex))
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ t, c < X t ω} from hex)]
    exact zero_le

lemma Tplus_le_GG {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (x b c' : ℝ) (hc : c' < b - x) (ω : Ω) :
    ENNReal.ofReal (Exit.discount q (Exit.Tplus x X b ω)) ≤ GG X q c' ω := by
  generalize hT : Exit.Tplus x X b ω = T
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top, ENNReal.ofReal_zero]; exact zero_le
  | coe t =>
    obtain ⟨hex, hle⟩ := pass_le_of_Tplus x b c' hc ω t hT
    unfold GG
    rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ t, c' < X t ω} from hex), discount_coe]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : (Markov92562e40.pass X c' ω : ℝ) ≤ t := by exact_mod_cast hle
    nlinarith

theorem S_up_laplace_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X)
    {q : ℝ} (hq : 0 < q) {y b : ℝ} (hyb : y < b) :
    ∫ ω, Exit.discount q (Exit.Tplus y X b ω) ∂P = Real.exp (-(kap P X q * (b - y))) := by
  set c := b - y with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hX0 := hX.isSNLevy.start_zero
  set cs : ℕ → ℝ := fun n => c - c / 2 * (1 / ((n : ℝ) + 1)) with hcs
  have hcs_lt : ∀ n, cs n < c := fun n => by
    have : 0 < c / 2 * (1 / ((n : ℝ) + 1)) := by positivity
    simp only [hcs]; linarith
  have hcs_pos : ∀ n, 0 < cs n := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have : c / 2 * (1 / ((n : ℝ) + 1)) ≤ c / 2 := by
      calc c / 2 * (1 / ((n : ℝ) + 1)) ≤ c / 2 * 1 := by gcongr
        _ = c / 2 := mul_one _
    simp only [hcs]; linarith
  have hcs_tend : Tendsto cs atTop (𝓝 c) := by
    have := (tendsto_const_nhds (x := c)).sub
      ((tendsto_const_nhds (x := c / 2)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [mul_zero, sub_zero] at this
    exact this
  set H : Ω → ℝ≥0∞ := fun ω => ⨅ n, GG X q (cs n) ω with hH
  have hHm : Measurable H := Measurable.iInf fun n => measurable_GG hX.isSNLevy q (cs n)
  have hlow : ∀ ω, GG X q c ω ≤ ENNReal.ofReal (Exit.discount q (Exit.Tplus y X b ω)) :=
    fun ω => GG_le_Tplus hX0 hq.le y b c hc.le (by rw [hc_def]; linarith) ω
  have hup : ∀ ω, ENNReal.ofReal (Exit.discount q (Exit.Tplus y X b ω)) ≤ H ω :=
    fun ω => le_iInf fun n => Tplus_le_GG hq.le y b (cs n) (hcs_lt n) ω
  have hintH : ∫⁻ ω, H ω ∂P ≤ ∫⁻ ω, GG X q c ω ∂P := by
    rw [lintegral_GG 𝓕 P X hX hq.le hc]
    have htend : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(kap P X q * cs n)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(kap P X q * c))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul hcs_tend).neg))
    refine ge_of_tendsto' htend fun n => ?_
    rw [← lintegral_GG 𝓕 P X hX hq.le (hcs_pos n)]
    exact lintegral_mono fun ω => iInf_le _ n
  have hae : GG X q c =ᵐ[P] H :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω => (hlow ω).trans (hup ω))
      (by rw [lintegral_GG 𝓕 P X hX hq.le hc]; exact ENNReal.ofReal_ne_top)
      hHm.aemeasurable hintH
  have hF : (fun ω => Exit.discount q (Exit.Tplus y X b ω)) =ᵐ[P] fun ω => (GG X q c ω).toReal := by
    filter_upwards [hae] with ω hω
    have h1 : ENNReal.ofReal (Exit.discount q (Exit.Tplus y X b ω)) = GG X q c ω :=
      le_antisymm (hω ▸ hup ω) (hlow ω)
    rw [← h1, ENNReal.toReal_ofReal (discount_nonneg _ _)]
  rw [integral_congr_ae hF, integral_toReal (measurable_GG hX.isSNLevy q c).aemeasurable
    (ae_of_all _ fun ω => GG_lt_top X q c ω), lintegral_GG 𝓕 P X hX hq.le hc,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem S_Tplus_zero_ae_pf {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    ∀ᵐ ω ∂P, Exit.Tplus 0 X 0 ω = 0 := by
  have hX0 := hX.isSNLevy.start_zero
  set cs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hcs
  have hcs_pos : ∀ n, 0 < cs n := fun n => by simp only [hcs]; positivity
  have hcs_tend : Tendsto cs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set H : Ω → ℝ≥0∞ := fun ω => ⨆ n, GG X 1 (cs n) ω with hH
  have hHm : Measurable H := Measurable.iSup fun n => measurable_GG hX.isSNLevy 1 (cs n)
  have hlow : ∀ ω, H ω ≤ ENNReal.ofReal (Exit.discount 1 (Exit.Tplus 0 X 0 ω)) :=
    fun ω => iSup_le fun n => GG_le_Tplus hX0 zero_le_one 0 0 (cs n) (hcs_pos n).le
      (by linarith [hcs_pos n]) ω
  have hup : ∀ ω, ENNReal.ofReal (Exit.discount 1 (Exit.Tplus 0 X 0 ω)) ≤ 1 := fun ω =>
    ENNReal.ofReal_le_one.mpr (discount_le_one zero_le_one _)
  have hint : ∫⁻ _ω, (1 : ℝ≥0∞) ∂P ≤ ∫⁻ ω, H ω ∂P := by
    rw [lintegral_const, measure_univ, mul_one]
    have htend : Tendsto (fun n => ENNReal.ofReal (Real.exp (-(kap P X 1 * cs n)))) atTop
        (𝓝 (ENNReal.ofReal (Real.exp (-(kap P X 1 * 0))))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul hcs_tend).neg))
    rw [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one] at htend
    refine le_of_tendsto' htend fun n => ?_
    rw [← lintegral_GG 𝓕 P X hX zero_le_one (hcs_pos n)]
    exact lintegral_mono fun ω => le_iSup (fun n => GG X 1 (cs n) ω) n
  have hae : H =ᵐ[P] fun _ => 1 :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω => (hlow ω).trans (hup ω))
      (ne_top_of_le_ne_top (b := ∫⁻ _ω, (1 : ℝ≥0∞) ∂P) (by simp)
        (lintegral_mono fun ω => (hlow ω).trans (hup ω)))
      aemeasurable_const hint
  filter_upwards [hae] with ω hω
  have h1 : ENNReal.ofReal (Exit.discount 1 (Exit.Tplus 0 X 0 ω)) = 1 :=
    le_antisymm (hup ω) (hω ▸ hlow ω)
  rw [ENNReal.ofReal_eq_one] at h1
  generalize hT : Exit.Tplus 0 X 0 ω = T at h1
  induction T using WithTop.recTopCoe with
  | top => rw [discount_top] at h1; norm_num at h1
  | coe t =>
    rw [discount_coe, Real.exp_eq_one_iff] at h1
    have : (t : ℝ) = 0 := by linarith
    have ht0 : t = 0 := by exact_mod_cast this
    rw [ht0]; rfl


end Avram2004.EX.INFRA

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevyWrt 𝓕 P X) :
    ∀ᵐ ω ∂P, Exit.Tplus 0 X 0 ω = 0 :=
  @Avram2004.EX.INFRA.S_Tplus_zero_ae_pf Ω m 𝓕 P _ X hX
