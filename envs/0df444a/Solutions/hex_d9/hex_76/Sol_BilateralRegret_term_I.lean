-- Prove2me | solution 1 for BilateralRegret.term_I
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:27:10.283476+00:00
-- url     : https://prove2.me/submissions/68e2c3b8-657c-4608-8d7c-31b4b49462ad

import Mathlib
import Definitions.hex_ec.hex_e1.Def_BilateralRegret_sbPrice

open MeasureTheory Set

namespace BilateralRegretTermI

open BilateralRegret

lemma gft_le (p q s b : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    GFT q s b ≤ GFT p s b + (Ioc p q).indicator 1 s + (Ico q p).indicator 1 b := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hb0, hb1⟩ := hb
  simp only [GFT, ind, Set.indicator, Set.mem_Ioc, Set.mem_Ico, Pi.one_apply]
  rcases lt_or_ge p s with h1 | h1 <;> rcases lt_or_ge b p with h2 | h2 <;>
    rcases lt_or_ge q s with h3 | h3 <;> rcases lt_or_ge b q with h4 | h4 <;>
    split_ifs <;> first | linarith | (exfalso; simp_all)

lemma gft_comp_measurable {Ω : Type*} [MeasurableSpace Ω] (S B : Ω → ℝ) (hSm : Measurable S)
    (hBm : Measurable B) (p : ℝ) : Measurable (fun ω => GFT p (S ω) (B ω)) := by
  have : (fun ω => GFT p (S ω) (B ω)) = fun ω =>
      Set.indicator {x : ℝ × ℝ | x.1 ≤ p ∧ p ≤ x.2} (fun x => x.2 - x.1) (S ω, B ω) := by
    funext ω
    simp only [GFT, ind, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp
  rw [this]
  refine (Measurable.indicator (by fun_prop) ?_).comp (hSm.prodMk hBm)
  exact (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_const measurable_snd)

lemma gft_comp_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    Integrable (fun ω => GFT p (S ω) (B ω)) P := by
  refine Integrable.of_bound (C := 1) (gft_comp_measurable S B hSm hBm p).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  obtain ⟨hs0, hs1⟩ := hS ω
  obtain ⟨hb0, hb1⟩ := hB ω
  simp only [GFT, ind, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith [h.1, h.2]
  · simp

lemma real_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (hX : Measurable X)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : DensityBoundedBy M (P.map X)) (A : Set ℝ) (hA : MeasurableSet A)
    (c : ℝ) (hc : volume A ≤ ENNReal.ofReal c) (hc0 : 0 ≤ c) :
    P.real (X ⁻¹' A) ≤ M * c := by
  have h1 : P (X ⁻¹' A) ≤ ENNReal.ofReal (M * c) := by
    rw [← Measure.map_apply hX hA, ENNReal.ofReal_mul hM0]
    exact (hM A hA).trans (mul_le_mul_right hc _)
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hM0 hc0) h1

lemma one_side {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Icc (0 : ℝ) 1)
    (M : ℝ) (hM0 : 0 ≤ M) (hMS : DensityBoundedBy M (P.map S))
    (hMB : DensityBoundedBy M (P.map B)) (p q : ℝ) :
    ∫ ω, GFT q (S ω) (B ω) ∂P - ∫ ω, GFT p (S ω) (B ω) ∂P ≤ 2 * M * |p - q| := by
  have hmS : MeasurableSet (S ⁻¹' Ioc p q) := hSm measurableSet_Ioc
  have hmB : MeasurableSet (B ⁻¹' Ico q p) := hBm measurableSet_Ico
  have i1 : Integrable ((S ⁻¹' Ioc p q).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hmS
  have i2 : Integrable ((B ⁻¹' Ico q p).indicator (1 : Ω → ℝ)) P :=
    (integrable_const 1).indicator hmB
  have i0 := gft_comp_integrable P S B hSm hBm hS hB p
  have hint : ∫ ω, GFT q (S ω) (B ω) ∂P ≤ ∫ ω, GFT p (S ω) (B ω) ∂P
      + P.real (S ⁻¹' Ioc p q) + P.real (B ⁻¹' Ico q p) := by
    calc ∫ ω, GFT q (S ω) (B ω) ∂P
        ≤ ∫ ω, (GFT p (S ω) (B ω) + (S ⁻¹' Ioc p q).indicator 1 ω
            + (B ⁻¹' Ico q p).indicator 1 ω) ∂P := by
          refine integral_mono (gft_comp_integrable P S B hSm hBm hS hB q)
            ((i0.add i1).add i2) fun ω => ?_
          have := gft_le p q (S ω) (B ω) (hS ω) (hB ω)
          simpa [Set.indicator] using this
      _ = _ := by
          rw [integral_add (f := fun ω => GFT p (S ω) (B ω) + (S ⁻¹' Ioc p q).indicator 1 ω)
            (i0.add i1) i2, integral_add i0 i1, integral_indicator_one hmS,
            integral_indicator_one hmB]
  have hvS : volume (Ioc p q) ≤ ENNReal.ofReal |p - q| := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_le_ofReal (by rw [abs_sub_comm]; exact le_abs_self _)
  have hvB : volume (Ico q p) ≤ ENNReal.ofReal |p - q| := by
    rw [Real.volume_Ico]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have e1 := real_le P S hSm M hM0 hMS _ measurableSet_Ioc _ hvS (abs_nonneg _)
  have e2 := real_le P B hBm M hM0 hMB _ measurableSet_Ico _ hvB (abs_nonneg _)
  linarith


instance unif_isProb : IsProbabilityMeasure unif := by
  constructor
  simp [unif, Real.volume_Icc]

lemma clamp_mem (x : ℝ) : max 0 (min 1 x) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_ae (μ : Measure ℝ) (h : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    (fun x : ℝ => max 0 (min 1 x)) =ᵐ[μ] id := by
  have : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := measure_eq_zero_iff_ae_notMem.mp h |>.mono fun x hx => by
    simpa using hx
  filter_upwards [this] with x hx
  simp [hx.1, hx.2]

lemma map_clamp (μ : Measure ℝ) (h : μ (Icc (0 : ℝ) 1)ᶜ = 0) :
    μ.map (fun x : ℝ => max 0 (min 1 x)) = μ := by
  rw [Measure.map_congr (clamp_ae μ h), Measure.map_id]

lemma one_side_prod (μS μB : Measure ℝ) [IsProbabilityMeasure μS] [IsProbabilityMeasure μB]
    (hS : μS (Icc (0 : ℝ) 1)ᶜ = 0) (hB : μB (Icc (0 : ℝ) 1)ᶜ = 0)
    (M : ℝ) (hM0 : 0 ≤ M) (hMS : DensityBoundedBy M μS) (hMB : DensityBoundedBy M μB) (p q : ℝ) :
    ∫ x, GFT q x.1 x.2 ∂(μS.prod μB) - ∫ x, GFT p x.1 x.2 ∂(μS.prod μB) ≤ 2 * M * |p - q| := by
  set S : ℝ × ℝ → ℝ := fun x => max 0 (min 1 x.1)
  set B : ℝ × ℝ → ℝ := fun x => max 0 (min 1 x.2)
  have hSm : Measurable S := by fun_prop
  have hBm : Measurable B := by fun_prop
  have hcm : Measurable (fun x : ℝ => max 0 (min 1 x)) := by fun_prop
  have mS : (μS.prod μB).map S = μS := by
    rw [show S = (fun x : ℝ => max 0 (min 1 x)) ∘ Prod.fst from rfl,
      ← Measure.map_map hcm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      map_clamp μS hS]
  have mB : (μS.prod μB).map B = μB := by
    rw [show B = (fun x : ℝ => max 0 (min 1 x)) ∘ Prod.snd from rfl,
      ← Measure.map_map hcm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      map_clamp μB hB]
  have aS : ∀ᵐ x ∂(μS.prod μB), S x = x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (clamp_ae μS hS)
  have aB : ∀ᵐ x ∂(μS.prod μB), B x = x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (clamp_ae μB hB)
  have key := one_side (μS.prod μB) S B hSm hBm (fun x => clamp_mem _) (fun x => clamp_mem _) M hM0
    (by rw [mS]; exact hMS) (by rw [mB]; exact hMB) p q
  have e : ∀ r : ℝ, ∫ x, GFT r (S x) (B x) ∂(μS.prod μB) = ∫ x, GFT r x.1 x.2 ∂(μS.prod μB) :=
    fun r => integral_congr_ae (by filter_upwards [aS, aB] with x h1 h2; rw [h1, h2])
  rwa [e, e] at key

lemma round_eq (μS μB : Measure ℝ) [IsProbabilityMeasure μS] [IsProbabilityMeasure μB]
    (T : ℕ) (t : Fin T) (p : ℝ) :
    ∫ ω, GFT p (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T)
      = ∫ x, GFT p x.1 x.2 ∂(μS.prod μB) := by
  have hm : Measurable (fun ω : Scenario T => ω.1 t) := (measurable_pi_apply t).comp measurable_fst
  have hmap : (scenario μS μB T).map (fun ω : Scenario T => ω.1 t) = μS.prod μB := by
    rw [show (fun ω : Scenario T => ω.1 t) = (fun f : Fin T → ℝ × ℝ => f t) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply t) measurable_fst, scenario, Measure.map_fst_prod,
      measure_univ, one_smul]
    exact (measurePreserving_eval (fun _ : Fin T => μS.prod μB) t).map_eq
  rw [← hmap, integral_map hm.aemeasurable]
  · rfl
  · exact (gft_comp_measurable Prod.fst Prod.snd measurable_fst measurable_snd p).aestronglyMeasurable

lemma card_bandit (T₀ T : ℕ) (hT : T₀ ≤ T) : ((banditRounds T₀ T).card : ℝ) = (T : ℝ) - T₀ := by
  have : (banditRounds T₀ T).card = T - T₀ := by
    have h : (banditRounds T₀ T).map Fin.valEmbedding = Finset.Ico T₀ T := by
      ext n
      simp only [banditRounds, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      exact ⟨fun ⟨t, h1, h2⟩ => h2 ▸ ⟨h1, t.2⟩, fun ⟨h1, h2⟩ => ⟨⟨n, h2⟩, h1, rfl⟩⟩
    rw [← Finset.card_map Fin.valEmbedding, h, Nat.card_Ico]
  rw [this, Nat.cast_sub hT]

lemma grid_close (K : ℕ) (hK : 1 ≤ K) (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin K, |p - grid K k| ≤ 1 / ((K : ℝ) + 1) := by
  obtain ⟨hp0, hp1⟩ := hp
  set x := p * ((K : ℝ) + 1)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ (K : ℝ) + 1 := by nlinarith
  refine ⟨⟨min (K - 1) ⌊x⌋₊, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩, ?_⟩
  set k := min (K - 1) ⌊x⌋₊ with hk
  have hlo : (k : ℝ) ≤ x := by
    have : (k : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast min_le_right _ _
    exact this.trans (Nat.floor_le hx0)
  have hhi : x ≤ (k : ℝ) + 2 := by
    rcases min_choice (K - 1) ⌊x⌋₊ with h | h
    · have : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK]; simp
      rw [hk, h, this]; linarith
    · rw [hk, h]; linarith [Nat.lt_floor_add_one x]
  have e : p - grid K ⟨k, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
      = (x - ((k : ℝ) + 1)) / ((K : ℝ) + 1) := by
    simp only [grid, x]; field_simp
  rw [e, abs_div, abs_of_pos hK1, div_le_div_iff_of_pos_right hK1, abs_le]
  constructor <;> linarith

end BilateralRegretTermI

open MeasureTheory BilateralRegret BilateralRegretTermI in
theorem solution (μS μB : Measure ℝ) [IsProbabilityMeasure μS] [IsProbabilityMeasure μB]
    (hS : μS (Set.Icc (0 : ℝ) 1)ᶜ = 0) (hB : μB (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (T₀ K T : ℕ) (hT₀ : 1 ≤ T₀) (hK : 1 ≤ K) (hT : T₀ ≤ T)
    (M : ℝ) (hMS : DensityBoundedBy M μS) (hMB : DensityBoundedBy M μB)
    (pstar : ℝ) (hpstar : pstar ∈ Set.Icc (0 : ℝ) 1) (kstar : Fin K)
    (hkstar : ∀ k : Fin K, |pstar - grid K kstar| ≤ |pstar - grid K k|) :
    ∑ t ∈ banditRounds T₀ T,
        ((∫ ω, GFT pstar (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T))
          - ∫ ω, GFT (grid K kstar) (sellerVal ω t) (buyerVal ω t) ∂(scenario μS μB T))
        ≤ 4 * M * |pstar - grid K kstar| * ((T : ℝ) - T₀) ∧
      4 * M * |pstar - grid K kstar| * ((T : ℝ) - T₀) ≤ 4 * M / ((K : ℝ) + 1) * ((T : ℝ) - T₀) := by
  have hM0 : 0 ≤ M := by
    by_contra h
    have h1 := hMS Set.univ MeasurableSet.univ
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h), zero_mul, measure_univ] at h1
    exact one_ne_zero (le_antisymm h1 zero_le)
  have hTT : (0 : ℝ) ≤ (T : ℝ) - T₀ := by
    have : (T₀ : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  have hd : 0 ≤ |pstar - grid K kstar| := abs_nonneg _
  constructor
  · simp_rw [round_eq]
    have hb := one_side_prod μS μB hS hB M hM0 hMS hMB (grid K kstar) pstar
    rw [abs_sub_comm] at hb
    calc _ ≤ ∑ t ∈ banditRounds T₀ T, 4 * M * |pstar - grid K kstar| :=
          Finset.sum_le_sum fun _ _ => by nlinarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_bandit T₀ T hT]; ring
  · obtain ⟨k, hk⟩ := grid_close K hK pstar hpstar
    have h1 := (hkstar k).trans hk
    have : 4 * M * |pstar - grid K kstar| ≤ 4 * M / ((K : ℝ) + 1) := by
      calc 4 * M * |pstar - grid K kstar| ≤ 4 * M * (1 / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right this hTT
