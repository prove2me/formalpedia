-- Prove2me | solution 1 for RetailerLedMarketplaces.CapacityAllocation.mode_two_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:23:12.579638+00:00
-- url     : https://prove2.me/submissions/b5257541-3c60-43c6-aac7-4f3551d67c62

import Theorems.hex_68.hex_ec.Thm_RetailerLedMarketplaces_CapacityAllocation_marginal_profit
import Theorems.hex_01.hex_a5.Thm_RetailerLedMarketplaces_CapacityAllocation_crossover
import Theorems.hex_df.hex_a6.Thm_RetailerLedMarketplaces_CapacityAllocation_cdf_quantile
import Theorems.hex_29.hex_d4.Thm_RetailerLedMarketplaces_CapacityAllocation_seller_entry
import Theorems.hex_5b.hex_0e.Thm_RetailerLedMarketplaces_CapacityAllocation_optimal_response_equilibrium
import Theorems.hex_73.hex_59.Thm_Bathtub_setLIntegral_le_of_level

open MeasureTheory Set RetailerMarketplace.Entry Filter
noncomputable section
attribute [local instance] Classical.propDecidable

open RetailerLedMarketplaces.CapacityAllocation in
theorem solution (p : Parameters) (hsteer : 1 / 2 ≤ p.lam) (hfee : p.f < 1)
    (d : ProductLaw p.c) (k : ℝ) (hk : k ∈ Icc 0 1) (hmode : capacityThreshold p d < k) :
    (∃ l h : ℝ, ThresholdSystem p d k l h ∧
      d.measure (modeTwoAssortment p l h) = ENNReal.ofReal k ∧
      RetailerOptimal p d k (sellerEntry p) (modeTwoAssortment p l h) ∧
      IsEquilibrium p d k (sellerEntry p) (modeTwoAssortment p l h) ∧
      (k = 1 → l = p.c ∧ h = sellerThresholdReal p) ∧
      ∀ v ∈ Ici p.c, configuration (sellerEntry p) (modeTwoAssortment p l h) v =
        if v < l then .empty else if v < sellerThresholdReal p then .sbm
        else if v < h then .sbt else .sbmt) ∧
    (∀ l h l' h' : ℝ, ThresholdSystem p d k l h → ThresholdSystem p d k l' h' →
      SameProducts p d (modeTwoAssortment p l h) (modeTwoAssortment p l' h') ∧
      (StrictMonoOn (cdf d) (Ici p.c) → l = l' ∧ h = h')) ∧
    (k = 1 → ThresholdSystem p d k p.c (sellerThresholdReal p) ∧
      (1 - cdf d (sellerThresholdReal p)) +
        (cdf d (sellerThresholdReal p) - cdf d p.c) = 1) := by
  haveI := d.probability
  obtain ⟨hD, hN, hform, hzero, hpos, hsmono, -, hmeasnn, hdecomp⟩ :=
    RetailerLedMarketplaces.CapacityAllocation.marginal_profit p hsteer hfee
  obtain ⟨-, hcvT, hvTvS, hcross, -, -, -, -, hkb, -, -, -, -, -, -⟩ :=
    RetailerLedMarketplaces.CapacityAllocation.crossover p hsteer hfee d
  obtain ⟨hsing, hcont, hGmono, hGbnd, hGbelow, hIci, hIco, -⟩ :=
    RetailerLedMarketplaces.CapacityAllocation.cdf_quantile p d
  have hse := RetailerLedMarketplaces.CapacityAllocation.seller_entry p
  have hE : sellerEntry p = Ici (sellerThresholdReal p) := hse.2.2.1 hfee
  have hEq := (RetailerLedMarketplaces.CapacityAllocation.optimal_response_equilibrium p hsteer
    d k).2
  set vT := sellerThresholdReal p with hvT
  set vS := crossoverReal p with hvS
  set G := cdf d with hG
  set K := (1 - p.f) * (p.lam - p.f * (1 - p.lam)) / (1 - p.f * (1 - p.lam)) with hK
  have hKpos : 0 < K := div_pos (mul_pos (by linarith) hN) hD
  have hlin : ∀ v, vT ≤ v → entryGain p v = (v - vT) * K := by
    intro v hv
    rw [(hform v hv).1, marginalFormula, hK, mul_div_assoc]; rfl
  have hmono : MonotoneOn (entryGain p) (Ici vT) := hsmono.monotoneOn
  have hGc : G p.c = 0 := hGbelow p.c le_rfl
  -- gain in the equilibrium entry history
  have hgain : ∀ v, (if v ∈ sellerEntry p then entryGain p v else piSBM p.c v) =
      if vT ≤ v then entryGain p v else v - p.c := by
    intro v; rw [hE]; simp [piSBM, mem_Ici]
  -- measure of the Mode II assortment
  have hmass : ∀ l h : ℝ, p.c ≤ l → l ≤ vT → vT ≤ h →
      d.measure (modeTwoAssortment p l h) = ENNReal.ofReal ((1 - G h) + (G vT - G l)) := by
    intro l h hl1 hl2 hh
    have hdisj : Disjoint (Ico l vT) (Ici h) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; exact absurd (lt_of_lt_of_le hx1.2 hh) (not_lt.2 hx2)
    rw [modeTwoAssortment, ← hvT, measure_union hdisj measurableSet_Ici, hIco l vT hl2, hIci h,
      ← ENNReal.ofReal_add (by linarith [hGmono hl2]) (by linarith [(hGbnd h).2])]
    ring_nf
  -- optimality of any solution of the threshold system
  have hopt : ∀ l h : ℝ, ThresholdSystem p d k l h →
      RetailerOptimal p d k (sellerEntry p) (modeTwoAssortment p l h) := by
    rintro l h ⟨⟨hl1, hl2⟩, ⟨hh1, hh2⟩, hlh, heq⟩
    have hmeasA : MeasurableSet (modeTwoAssortment p l h) :=
      measurableSet_Ico.union measurableSet_Ici
    have hsubA : modeTwoAssortment p l h ⊆ Ici p.c := by
      rintro x (hx | hx)
      · exact le_trans hl1 hx.1
      · exact le_trans hcvT (le_trans hh1 hx)
    have hmA : d.measure (modeTwoAssortment p l h) = ENNReal.ofReal k := by
      rw [hmass l h hl1 hl2 hh1, heq]
    obtain ⟨hm, hnn⟩ := hmeasnn d (sellerEntry p) _ hse.1 hse.2.1 hmeasA hsubA
    refine ⟨⟨hmeasA, hsubA, hmA.le⟩, hm, hnn, fun b hb => ?_⟩
    obtain ⟨hbm, hbc, hbk⟩ := hb
    rw [hdecomp d b hbm hbc, hdecomp d _ hmeasA hsubA]
    refine add_le_add le_rfl ?_
    unfold incrementalProfit
    refine Bathtub.setLIntegral_le_of_level d.measure _ _ _ hmeasA hbm
      (ENNReal.ofReal (l - p.c)) (Eventually.of_forall fun x hxa _ => ?_)
      (Eventually.of_forall fun x hxb hxa => ?_) (Or.inl (hmA ▸ hbk))
    · apply ENNReal.ofReal_le_ofReal
      rw [hgain x]
      rcases hxa with hx | hx
      · rw [if_neg (not_le.2 hx.2)]; linarith [hx.1]
      · have hx' : vT ≤ x := le_trans hh1 hx
        rw [if_pos hx', hlh]
        exact hmono hh1 hx' hx
    · apply ENNReal.ofReal_le_ofReal
      rw [hgain x]
      have hxc : p.c ≤ x := hbc hxb
      simp only [modeTwoAssortment, mem_union, mem_Ico, mem_Ici] at hxa
      rw [← hvT] at hxa
      push Not at hxa
      by_cases hxv : vT ≤ x
      · rw [if_pos hxv, hlh]
        exact hmono hxv hh1 hxa.2.le
      · rw [if_neg hxv]
        have : x < l := by
          by_contra hcon; push Not at hcon
          exact hxv (hxa.1 hcon)
        linarith
  -- configuration
  have hconf : ∀ l h : ℝ, l ≤ vT → vT ≤ h → ∀ v ∈ Ici p.c,
      configuration (sellerEntry p) (modeTwoAssortment p l h) v =
        if v < l then .empty else if v < vT then .sbm else if v < h then .sbt else .sbmt := by
    intro l h hl hh v _
    rw [hE]
    unfold configuration modeTwoAssortment
    rw [← hvT]
    by_cases h1 : v < l
    · have h2 : v < vT := lt_of_lt_of_le h1 hl
      have h3 : v < h := lt_of_lt_of_le h2 hh
      simp [h1, h2, h3, not_le.2 h1, not_le.2 h2, not_le.2 h3]
    · by_cases h2 : v < vT
      · have h3 : v < h := lt_of_lt_of_le h2 hh
        simp [h1, h2, h3, not_lt.1 h1, not_le.2 h2, not_le.2 h3]
      · by_cases h3 : v < h
        · simp [h1, h2, h3, not_le.2 h3, not_lt.1 h2]
        · simp [h1, h2, h3, not_lt.1 h3, not_lt.1 h2]
  -- existence
  have hexist : ∃ l h : ℝ, ThresholdSystem p d k l h ∧ (k = 1 → l = p.c ∧ h = vT) := by
    set φ : ℝ → ℝ := fun h => (h - vT) * K + p.c with hφ
    set F : ℝ → ℝ := fun h => (1 - G h) + (G vT - G (φ h)) with hF
    have hFc : Continuous F := by
      have : Continuous φ := by fun_prop
      exact (continuous_const.sub hcont).add (continuous_const.sub (hcont.comp this))
    have hφvS : φ vS = vT := by
      have := hcross
      rw [hlin vS hvTvS, piSBM] at this
      simp only [hφ]; linarith
    have hFvT : F vT = 1 := by simp [hF, hφ, hGc]
    have hFvS : F vS = capacityThreshold p d := by simp only [hF]; rw [hφvS, hkb]; ring
    have hsys : ∀ h, vT ≤ h → h ≤ vS → F h = k → ThresholdSystem p d k (φ h) h := by
      intro h hh1 hh2 hFh
      refine ⟨⟨?_, ?_⟩, ⟨hh1, hh2⟩, ?_, hFh⟩
      · simp only [hφ]; nlinarith
      · have : (h - vT) * K ≤ (vS - vT) * K := mul_le_mul_of_nonneg_right (by linarith) hKpos.le
        have h2 : φ vS = (vS - vT) * K + p.c := rfl
        rw [hφvS] at h2
        simp only [hφ]; linarith
      · rw [hlin h hh1]; simp only [hφ]; ring
    by_cases hk1 : k = 1
    · refine ⟨φ vT, vT, hsys vT le_rfl hvTvS (by rw [hFvT, hk1]), fun _ => ⟨?_, rfl⟩⟩
      simp [hφ]
    · have hmem : k ∈ Icc (F vS) (F vT) := ⟨by rw [hFvS]; exact hmode.le, by rw [hFvT]; exact hk.2⟩
      obtain ⟨h, ⟨hh1, hh2⟩, hFh⟩ := intermediate_value_Icc' hvTvS hFc.continuousOn hmem
      exact ⟨φ h, h, hsys h hh1 hh2 hFh, fun h' => absurd h' hk1⟩
  -- uniqueness helper
  have huniq : ∀ l h l' h' : ℝ, ThresholdSystem p d k l h → ThresholdSystem p d k l' h' →
      h ≤ h' → l ≤ l' ∧ G h = G h' ∧ G l = G l' := by
    rintro l h l' h' ⟨⟨hl1, hl2⟩, ⟨hh1, hh2⟩, hlh, heq⟩ ⟨⟨hl1', hl2'⟩, ⟨hh1', hh2'⟩, hlh', heq'⟩ hhh
    have hll : l ≤ l' := by
      have := hmono hh1 hh1' hhh
      linarith
    have a1 := hGmono hhh
    have a2 := hGmono hll
    refine ⟨hll, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨l, h, hsys, hk1⟩ := hexist
    have hsys' := hsys
    obtain ⟨⟨hl1, hl2⟩, ⟨hh1, hh2⟩, hlh, heq⟩ := hsys'
    have hO := hopt l h hsys
    exact ⟨l, h, hsys, by rw [hmass l h hl1 hl2 hh1, heq], hO, hEq _ hO, hk1,
      hconf l h hl2 hh1⟩
  · intro l h l' h' hs hs'
    have key : ∀ l h l' h' : ℝ, ThresholdSystem p d k l h → ThresholdSystem p d k l' h' →
        h ≤ h' → SameProducts p d (modeTwoAssortment p l h) (modeTwoAssortment p l' h') ∧
          (StrictMonoOn G (Ici p.c) → l = l' ∧ h = h') := by
      intro l h l' h' hs hs' hhh
      obtain ⟨hll, hGh, hGl⟩ := huniq l h l' h' hs hs' hhh
      obtain ⟨⟨hl1, hl2⟩, ⟨hh1, hh2⟩, hlh, -⟩ := hs
      obtain ⟨⟨hl1', hl2'⟩, ⟨hh1', hh2'⟩, hlh', -⟩ := hs'
      constructor
      · unfold SameProducts
        apply measure_mono_null (t := Ico l l' ∪ Ico h h')
        · rintro x (⟨hxa, hxa'⟩ | ⟨hxa', hxa⟩)
          · simp only [modeTwoAssortment, mem_union, mem_Ico, mem_Ici] at hxa hxa'
            push Not at hxa'
            rcases hxa with ⟨hx1, hx2⟩ | hx
            · left
              refine ⟨hx1, ?_⟩
              by_contra hc
              push Not at hc
              have := hxa'.1 hc
              linarith
            · right; exact ⟨hx, hxa'.2⟩
          · simp only [modeTwoAssortment, mem_union, mem_Ico, mem_Ici] at hxa hxa'
            push Not at hxa
            exfalso
            rcases hxa' with ⟨hx1, hx2⟩ | hx
            · have := hxa.1 (le_trans hll hx1)
              linarith
            · linarith [hxa.2]
        · apply measure_union_null
          · rw [hIco l l' hll, hGl, sub_self, ENNReal.ofReal_zero]
          · rw [hIco h h' hhh, hGh, sub_self, ENNReal.ofReal_zero]
      · intro hstrict
        have hhe : h = h' := by
          rcases hhh.lt_or_eq with hlt | heq
          · have := hstrict (le_trans hcvT hh1 : p.c ≤ h) (le_trans hcvT hh1' : p.c ≤ h') hlt
            rw [hGh] at this; exact absurd this (lt_irrefl _)
          · exact heq
        subst hhe
        exact ⟨by linarith, rfl⟩
    rcases le_total h h' with hhh | hhh
    · exact key l h l' h' hs hs' hhh
    · obtain ⟨h1, h2⟩ := key l' h' l h hs' hs hhh
      refine ⟨?_, fun hst => ⟨(h2 hst).1.symm, (h2 hst).2.symm⟩⟩
      unfold SameProducts at h1 ⊢
      rwa [union_comm]
  · intro hk1
    subst hk1
    have heq1 : (1 - G vT) + (G vT - G p.c) = 1 := by rw [hGc]; ring
    exact ⟨⟨⟨le_rfl, hcvT⟩, ⟨le_rfl, hvTvS⟩, by rw [hzero]; ring, heq1⟩, heq1⟩
