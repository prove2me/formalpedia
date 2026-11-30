-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.lemma_B1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:10:37.339474+00:00
-- url     : https://prove2.me/submissions/d60368bb-5eb6-409e-a06a-da947369e7f9

import Mathlib
import Definitions.hex_d2.hex_0c.Def_LargeBSP_Homog_Supplement_Extremes

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement

/-- Lemma B1, expressed as convergence of cdfs at every real x; the gamma-transform
limit is continuous everywhere, so this is precisely convergence in distribution. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hXlaw : ∀ i, Measure.map (X i) P = ν)
    (hν0 : ν (Set.Iio 0) = 0)
    (hfinite : BddAbove {x : ℝ | cdf ν x < 1})
    (α : ℝ) (L : ℝ → ℝ) (htail : EndpointTail ν α L) :
    ∀ (k : ℕ) (x : ℝ),
      Tendsto (fun N : ℕ => (P {ω |
        (upperOrder (fun i => X i ω) N k - endpoint ν) / extremeScale ν N ≤ x}).toReal)
        atTop (𝓝 (extremeCdf α k x)) := by
          set_option maxHeartbeats 1000000 in
            classical
            obtain ⟨hα, hL, htail⟩ := htail
            have hF0 : ∀ y : ℝ, y < 0 → cdf ν y = 0 := by
              intro y hy
              rw [cdf_eq_real, measureReal_def, measure_mono_null (Set.Iic_subset_Iio.mpr hy) hν0,
                ENNReal.toReal_zero]
            have hne : {y : ℝ | cdf ν y < 1}.Nonempty := ⟨-1, by change cdf ν (-1) < 1; rw [hF0 (-1) (by norm_num)]; norm_num⟩
            have he : ∀ y : ℝ, endpoint ν < y → cdf ν y = 1 := by
              intro y hy
              apply le_antisymm (cdf_le_one _ _)
              by_contra hh
              have : y ≤ endpoint ν := le_csSup hfinite (lt_of_not_ge hh)
              linarith
            have heb : ∀ y : ℝ, y < endpoint ν → cdf ν y < 1 := by
              intro y hy
              by_contra hh
              have h1 : cdf ν y = 1 := le_antisymm (cdf_le_one _ _) (le_of_not_gt hh)
              have hh : endpoint ν ≤ y := csSup_le hne (fun z hz => by
                by_contra hn
                have := monotone_cdf ν (le_of_not_ge hn)
                change cdf ν z < 1 at hz
                linarith)
              linarith
            have heq : cdf ν (endpoint ν) = 1 := by
              have ht : Tendsto (fun t : ℝ => cdf ν t) (𝓝[>] (endpoint ν)) (𝓝 (cdf ν (endpoint ν))) :=
                ((cdf ν).right_continuous _).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
              have hc : (fun t : ℝ => cdf ν t) =ᶠ[𝓝[>] (endpoint ν)] (fun _ => 1) := by
                filter_upwards [self_mem_nhdsWithin] with t ht
                exact he t ht
              exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' hc.symm)
            have hege : ∀ y : ℝ, endpoint ν ≤ y → cdf ν y = 1 := by
              intro y hy
              exact le_antisymm (cdf_le_one _ _) (heq ▸ monotone_cdf ν hy)
            have hLnz : ∀ᶠ t : ℝ in atTop, L t ≠ 0 := by
              have hh := (hL 1 zero_lt_one).eventually (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))
              filter_upwards [hh] with t ht
              simp only [one_mul] at ht
              intro hz
              simp [hz] at ht
            let g : ℝ → ℝ := fun t => 1 - cdf ν (endpoint ν - 1 / t)
            have hgpos : ∀ t : ℝ, 0 < t → 0 < g t := by
              intro t ht
              exact sub_pos.mpr (heb _ (sub_lt_self _ (one_div_pos.mpr ht)))
            have hgreg : ∀ c : ℝ, 0 < c →
                Tendsto (fun t : ℝ => g (c*t) / g t) atTop (𝓝 (c ^ (-α))) := by
              as_aux_lemma =>
                intro c hc
                have hevent : (fun t : ℝ => g (c*t) / g t) =ᶠ[atTop]
                    (fun t => c^(-α) * (L (c*t) / L t)) := by
                  filter_upwards [htail, (tendsto_id.const_mul_atTop hc).eventually htail,
                    hLnz, eventually_gt_atTop (0:ℝ)] with t ht hct hlt ht0
                  change 1 - cdf ν (endpoint ν - 1 / (c*t)) = (c*t)^(-α)*L (c*t) at hct
                  change (1-cdf ν (endpoint ν - 1/(c*t))) / (1-cdf ν (endpoint ν - 1/t)) = _
                  rw [ht, hct, Real.mul_rpow hc.le ht0.le]
                  field_simp [(Real.rpow_pos_of_pos ht0 (-α)).ne', hlt]
                simpa only [mul_one] using ((tendsto_const_nhds.mul (hL c hc)).congr' hevent.symm)
            have hg0 : Tendsto g atTop (𝓝 0) := by
              as_aux_lemma =>
                let G : ℝ → ℝ := fun t => g (max t 1)
                have hG : Antitone G := by
                  intro a b hab
                  change 1 - cdf ν (endpoint ν - 1 / max b 1) ≤
                    1 - cdf ν (endpoint ν - 1 / max a 1)
                  have hh : 1 / max b 1 ≤ 1 / max a 1 :=
                    one_div_le_one_div_of_le (by positivity) (max_le_max_right 1 hab)
                  linarith [monotone_cdf ν (show endpoint ν - 1 / max a 1 ≤ endpoint ν - 1 / max b 1 by linarith)]
                have hGb : BddBelow (Set.range G) := ⟨0, by
                  rintro _ ⟨t, rfl⟩
                  exact (hgpos _ (by positivity)).le⟩
                have hGt := tendsto_atTop_ciInf hG hGb
                have hge : G =ᶠ[atTop] g := by
                  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
                  simp [G, max_eq_left ht]
                have hgt : Tendsto g atTop (𝓝 (⨅ t, G t)) := hGt.congr' hge
                have h2t : Tendsto (fun t : ℝ => g (2*t)) atTop (𝓝 (⨅ t, G t)) :=
                  hgt.comp (tendsto_id.const_mul_atTop (by norm_num))
                have hmul : Tendsto (fun t : ℝ => g (2*t)) atTop
                    (𝓝 ((2:ℝ)^(-α) * (⨅ t, G t))) := by
                  apply ((hgreg 2 (by norm_num)).mul hgt).congr'
                  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
                  exact div_mul_cancel₀ _ (hgpos t ht).ne'
                have heq2 := tendsto_nhds_unique h2t hmul
                have hlt : (2:ℝ)^(-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
                have hz : (⨅ t, G t) = 0 := by nlinarith
                rwa [hz] at hgt
            have hepos : 0 < endpoint ν := by
              by_contra hh
              have hz : endpoint ν ≤ 0 := le_of_not_gt hh
              have hc : g =ᶠ[atTop] (fun _ => 1) := by
                filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
                dsimp [g]
                rw [hF0 _ (by have := one_div_pos.mpr ht; linarith), sub_zero]
              have : (0:ℝ) = 1 := tendsto_nhds_unique hg0 (tendsto_const_nhds.congr' hc.symm)
              norm_num at this
            have hq : ∀ s : ℝ, s ≤ 1 → 0 ≤ quantile (cdf ν) s ∧
                s ≤ cdf ν (quantile (cdf ν) s) ∧ quantile (cdf ν) s ≤ endpoint ν := by
              intro s hs
              have hset : {y : ℝ | 0 ≤ y ∧ s ≤ cdf ν y}.Nonempty :=
                ⟨endpoint ν, hepos.le, by rwa [heq]⟩
              have hb : BddBelow {y : ℝ | 0 ≤ y ∧ s ≤ cdf ν y} := ⟨0, fun _ h => h.1⟩
              have hq0 : 0 ≤ quantile (cdf ν) s := le_csInf hset (fun _ h => h.1)
              have hqe : quantile (cdf ν) s ≤ endpoint ν := csInf_le hb ⟨hepos.le, by rwa [heq]⟩
              have hqs : s ≤ cdf ν (quantile (cdf ν) s) := by
                apply ge_of_tendsto ((cdf ν).right_continuous (quantile (cdf ν) s) |>.mono_left
                  (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
                filter_upwards [self_mem_nhdsWithin] with t ht
                have hex : ∃ y ∈ {y : ℝ | 0 ≤ y ∧ s ≤ cdf ν y}, y < t :=
                  (csInf_lt_iff hb hset).mp ht
                obtain ⟨y, hy, hyt⟩ := hex
                exact hy.2.trans (monotone_cdf ν hyt.le)
              exact ⟨hq0, hqs, hqe⟩
            have hqlt : ∀ s y : ℝ, 0 < s → s ≤ 1 → y < quantile (cdf ν) s → cdf ν y < s := by
              intro s y hs0 hs hy
              by_cases hy0 : y < 0
              · rwa [hF0 _ hy0]
              · by_contra hh
                exact (not_le_of_gt hy) (csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_of_not_gt hy0, le_of_not_gt hh⟩)
            let a : ℕ → ℝ := extremeScale ν
            let q : ℕ → ℝ := fun N => quantile (cdf ν) (1 - 1 / (N:ℝ))
            have hqlevel : ∀ N : ℕ, 0 < N → 0 ≤ q N ∧ 1 - 1 / (N:ℝ) ≤ cdf ν (q N) ∧ q N ≤ endpoint ν := by
              intro N hN
              exact hq _ (by have hh := one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N); linarith)
            have hqstrict : ∀ N : ℕ, 0 < N → q N < endpoint ν := by
              intro N hN
              have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
              obtain ⟨t, ht, hgt⟩ := ((eventually_gt_atTop (0:ℝ)).and
                (hg0.eventually (Iio_mem_nhds (one_div_pos.mpr hn)))).exists
              have hFt : 1 - 1/(N:ℝ) ≤ cdf ν (endpoint ν - 1/t) := by
                dsimp [g] at hgt; linarith
              by_cases he0 : 0 ≤ endpoint ν - 1/t
              · exact lt_of_le_of_lt (csInf_le ⟨0, fun _ h => h.1⟩ ⟨he0, hFt⟩)
                  (sub_lt_self _ (one_div_pos.mpr ht))
              · have hqs : q N ≤ 0 := csInf_le ⟨0, fun _ h => h.1⟩
                  ⟨le_rfl, hFt.trans (monotone_cdf ν (le_of_not_ge he0))⟩
                exact hqs.trans_lt hepos
            have hapos : ∀ N : ℕ, 0 < N → 0 < a N := by
              intro N hN
              exact sub_pos.mpr (hqstrict N hN)
            have hqto : Tendsto q atTop (𝓝 (endpoint ν)) := by
              apply tendsto_order.mpr
              constructor
              · intro b hb
                have ht : Tendsto (fun N : ℕ => 1 - 1/(N:ℝ)) atTop (𝓝 1) := by
                  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
                filter_upwards [ht.eventually (Ioi_mem_nhds (heb b hb)), eventually_gt_atTop 0] with N hN hN0
                by_contra hh
                have hF := monotone_cdf ν (le_of_not_gt hh)
                have hqF := (hqlevel N hN0).2.1
                linarith
              · intro b hb
                filter_upwards [eventually_gt_atTop 0] with N hN
                exact (hqlevel N hN).2.2.trans_lt hb
            have ha0 : Tendsto a atTop (𝓝 0) := by
              change Tendsto (fun N => endpoint ν - q N) atTop (𝓝 0)
              simpa only [sub_self] using (tendsto_const_nhds (x := endpoint ν)).sub hqto
            let b : ℕ → ℝ := fun N => 1 / a N
            have hbtop : Tendsto b atTop atTop := by
              simpa only [b, one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp
                (tendsto_nhdsWithin_iff.mpr ⟨ha0, (eventually_gt_atTop 0).mono (fun N hN => hapos N hN)⟩)
            have hgb : ∀ᶠ N : ℕ in atTop, (N:ℝ) * g (b N) ≤ 1 := by
              filter_upwards [eventually_gt_atTop 0] with N hN
              have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
              have hid : endpoint ν - 1 / b N = q N := by dsimp [b,a,extremeScale,q]; simp only [one_div, inv_inv]; ring
              dsimp [g]
              rw [hid]
              have hh := (hqlevel N hN).2.1
              have heqN : (N:ℝ) * (1/(N:ℝ)) = 1 := mul_one_div_cancel hn.ne'
              nlinarith
            have hgbLower : ∀ c : ℝ, 0 < c → c < 1 →
                ∀ᶠ N : ℕ in atTop, 1 ≤ (N:ℝ) * g (c * b N) := by
              intro c hc hc1
              filter_upwards [eventually_gt_atTop 1] with N hN
              have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
              have hid : endpoint ν - 1 / (c*b N) < q N := by
                have haposN := hapos N (by omega)
                have hqN : q N = endpoint ν - a N := by dsimp [q,a,extremeScale]; ring
                rw [hqN]
                dsimp [b]
                have hh : a N < 1 / (c * (1/a N)) := by
                  field_simp
                  nlinarith
                linarith
              have hlt := hqlt (1 - 1/(N:ℝ)) _ (by
                have : (1:ℝ) < N := by exact_mod_cast hN
                exact sub_pos.mpr ((div_lt_one hn).mpr this)) (by have hh := one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N); linarith) hid
              dsimp [g]
              have heqN : (N:ℝ) * (1/(N:ℝ)) = 1 := mul_one_div_cancel hn.ne'
              nlinarith
            have hgbto : Tendsto (fun N : ℕ => (N:ℝ) * g (b N)) atTop (𝓝 1) := by
              as_aux_lemma =>
                apply tendsto_order.mpr
                constructor
                · intro z hz
                  have hcont : ContinuousAt (fun c : ℝ => c ^ α) (1:ℝ) := Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
                  obtain ⟨c, hc0, hc1, hzc⟩ : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ z < c^α := by
                    have ht0 : Tendsto (fun c : ℝ => c ^ α) (𝓝[<] (1:ℝ)) (𝓝 ((1:ℝ)^α)) :=
                      hcont.continuousWithinAt
                    have ht : Tendsto (fun c : ℝ => c ^ α) (𝓝[<] (1:ℝ)) (𝓝 1) := by
                      simpa only [Real.one_rpow] using ht0
                    have hcpos : ∀ᶠ c : ℝ in 𝓝[<] (1:ℝ), 0 < c :=
                      nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
                    have hclt : ∀ᶠ c : ℝ in 𝓝[<] (1:ℝ), c < 1 := self_mem_nhdsWithin
                    obtain ⟨c, hc, hc0, hc1⟩ := ((ht.eventually (Ioi_mem_nhds hz)).and (hcpos.and hclt)).exists
                    exact ⟨c,hc0,hc1,hc⟩
                  have hrat : Tendsto (fun N : ℕ => g (b N) / g (c*b N)) atTop (𝓝 (c^α)) := by
                    have hh := ((hgreg c hc0).comp hbtop).inv₀ (Real.rpow_pos_of_pos hc0 (-α)).ne'
                    simpa only [Function.comp_def, inv_div, Real.inv_rpow hc0.le, ← Real.rpow_neg hc0.le, neg_neg] using hh
                  filter_upwards [hgbLower c hc0 hc1, hrat.eventually (Ioi_mem_nhds hzc),
                    eventually_gt_atTop 0] with N hlow hratN hN
                  have hgN := hgpos (b N) (one_div_pos.mpr (hapos N hN))
                  have hgcN := hgpos (c*b N) (mul_pos hc0 (one_div_pos.mpr (hapos N hN)))
                  have hdiv : g (b N) / g (c*b N) ≤ (N:ℝ) * g (b N) := by
                    apply (div_le_iff₀ hgcN).mpr
                    nlinarith
                  exact hratN.trans_le hdiv
                · intro z hz
                  exact hgb.mono (fun N hN => hN.trans_lt hz)
            have hscaled : ∀ c : ℝ, 0 < c →
                Tendsto (fun N : ℕ => (N:ℝ) * (1-cdf ν (endpoint ν - c*a N))) atTop (𝓝 (c^α)) := by
              as_aux_lemma =>
                intro c hc
                have hh := hgbto.mul ((hgreg (1/c) (one_div_pos.mpr hc)).comp hbtop)
                have hp : (1/c)^(-α) = c^α := by rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]; simp
                rw [one_mul, hp] at hh
                apply hh.congr'
                filter_upwards [eventually_gt_atTop 0] with N hN
                have hn := (hapos N hN).ne'
                have hid : 1 / ((1/c)*b N) = c*a N := by dsimp [b]; field_simp
                dsimp [g]
                rw [hid]
                have hgn := (hgpos (b N) (one_div_pos.mpr (hapos N hN))).ne'
                change (N:ℝ) * g (b N) * ((1-cdf ν (endpoint ν-c*a N))/g (b N)) = _
                field_simp
            have horder : ∀ (v : ℕ → ℝ) (N k : ℕ), k < N → ∀ y : ℝ,
                upperOrder v N k ≤ y ↔ ((Finset.range N).filter (fun i => y < v i)).card ≤ k := by
              as_aux_lemma =>
                intro v N k hk y
                let r : ℕ → ℕ → Prop := fun i j => v j < v i ∨ (v i = v j ∧ i < j)
                have hr_irr : ∀ i, ¬ r i i := by intro i; simp [r]
                have hr_trans : ∀ i j l, r i j → r j l → r i l := by
                  intro i j l hij hjl
                  dsimp [r] at *
                  rcases hij with hij | ⟨hij,hij'⟩ <;> rcases hjl with hjl | ⟨hjl,hjl'⟩
                  · exact Or.inl (hjl.trans hij)
                  · exact Or.inl (hjl ▸ hij)
                  · exact Or.inl (hij ▸ hjl)
                  · exact Or.inr ⟨hij.trans hjl, hij'.trans hjl'⟩
                have hr_total : ∀ i j, i ≠ j → r i j ∨ r j i := by
                  intro i j hij
                  dsimp [r]
                  rcases lt_trichotomy (v i) (v j) with h | h | h
                  · exact Or.inr (Or.inl h)
                  · rcases lt_or_gt_of_ne hij with h' | h'
                    · exact Or.inl (Or.inr ⟨h,h'⟩)
                    · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
                  · exact Or.inl (Or.inl h)
                have hrank : ∀ i, rank v N i = ((Finset.range N).filter (fun j => r j i)).card := by
                  intro i
                  rfl
                have hlt : ∀ i j, i < N → j < N → r i j → rank v N i < rank v N j := by
                  intro i j hi hj hij
                  rw [hrank, hrank]
                  apply Finset.card_lt_card
                  apply Finset.ssubset_iff_subset_ne.mpr
                  constructor
                  · intro l hl
                    obtain ⟨hlN,hlr⟩ := Finset.mem_filter.mp hl
                    exact Finset.mem_filter.mpr ⟨hlN, hr_trans l i j hlr hij⟩
                  · intro heq
                    have hm : i ∈ (Finset.range N).filter (fun l => r l j) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hij⟩
                    rw [← heq] at hm
                    exact hr_irr i (Finset.mem_filter.mp hm).2
                have hbound : ∀ i, i < N → rank v N i < N := by
                  intro i hi
                  rw [hrank]
                  have hcN : ((Finset.range N).filter (fun j => r j i)).card < (Finset.range N).card := by
                    apply Finset.card_lt_card
                    apply Finset.ssubset_iff_subset_ne.mpr
                    refine ⟨Finset.filter_subset _ _, ?_⟩
                    intro heq
                    have hm := Finset.mem_range.mpr hi
                    rw [← heq] at hm
                    exact hr_irr i (Finset.mem_filter.mp hm).2
                  simpa only [Finset.card_range] using hcN
                have hinj : Set.InjOn (rank v N) (Finset.range N) := by
                  intro i hi j hj heq
                  by_contra hij
                  rcases hr_total i j hij with hh | hh
                  · have := hlt i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hh; omega
                  · have := hlt j i (Finset.mem_range.mp hj) (Finset.mem_range.mp hi) hh; omega
                have himg : (Finset.range N).image (rank v N) = Finset.range N := by
                  apply Finset.eq_of_subset_of_card_le
                  · intro j hj
                    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
                    exact Finset.mem_range.mpr (hbound i (Finset.mem_range.mp hi))
                  · rw [Finset.card_image_of_injOn hinj]
                obtain ⟨i, hi, hik⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr hk)
                have hsum : upperOrder v N k = v i := by
                  unfold upperOrder
                  apply Finset.sum_eq_single i
                  · intro j hj hji
                    obtain ⟨hjN,hjk⟩ := Finset.mem_filter.mp hj
                    exact False.elim (hji (hinj hjN hi (hjk.trans hik.symm)))
                  · intro hh
                    exact False.elim (hh (Finset.mem_filter.mpr ⟨hi,hik⟩))
                rw [hsum]
                constructor
                · intro hv
                  rw [← hik, hrank]
                  apply Finset.card_le_card
                  intro j hj
                  obtain ⟨hjN,hjy⟩ := Finset.mem_filter.mp hj
                  exact Finset.mem_filter.mpr ⟨hjN, Or.inl (hv.trans_lt hjy)⟩
                · intro hcount
                  by_contra hv
                  have hvi : y < v i := lt_of_not_ge hv
                  have hsub : insert i ((Finset.range N).filter (fun j => r j i)) ⊆
                      (Finset.range N).filter (fun j => y < v j) := by
                    intro j hj
                    rcases Finset.mem_insert.mp hj with rfl | hj
                    · exact Finset.mem_filter.mpr ⟨hi,hvi⟩
                    · obtain ⟨hjN,hjr⟩ := Finset.mem_filter.mp hj
                      refine Finset.mem_filter.mpr ⟨hjN, ?_⟩
                      rcases hjr with hjr | ⟨hjr,_⟩
                      · exact hvi.trans hjr
                      · exact hjr ▸ hvi
                  have hh := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_filter]; exact fun h => hr_irr i h.2),
                    ← hrank, hik] at hh
                  omega
            have hmass : ∀ N : ℕ, ∀ y : ℝ, ∀ j : ℕ,
                MeasurableSet {ω | ((Finset.range N).filter (fun i => y < X i ω)).card = j} ∧
                P.real {ω | ((Finset.range N).filter (fun i => y < X i ω)).card = j} =
                  (N.choose j : ℝ) * (1-cdf ν y)^j * (cdf ν y)^(N-j) := by
              as_aux_lemma =>
                intro N y j
                let T : Ω → Finset ℕ := fun ω => (Finset.range N).filter (fun i => y < X i ω)
                let E : Finset ℕ → Set Ω := fun A => {ω | T ω = A}
                have hsub : ∀ ω, T ω ⊆ Finset.range N := fun ω => Finset.filter_subset _ _
                have hEeq : ∀ A : Finset ℕ, A ⊆ Finset.range N →
                    E A = ⋂ i ∈ Finset.range N, X i ⁻¹' (if i ∈ A then Set.Ioi y else Set.Iic y) := by
                  intro A hA
                  ext ω
                  simp only [E, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
                  constructor
                  · intro heq i hi
                    by_cases hiA : i ∈ A
                    · simpa only [if_pos hiA, Set.mem_Ioi] using
                        (Finset.mem_filter.mp (show i ∈ T ω from heq.symm ▸ hiA)).2
                    · simp only [if_neg hiA, Set.mem_Iic]
                      by_contra hh
                      have hm : i ∈ T ω := Finset.mem_filter.mpr ⟨hi,lt_of_not_ge hh⟩
                      exact hiA (heq ▸ hm)
                  · intro hh
                    ext i
                    by_cases hi : i ∈ Finset.range N
                    · have hhi := hh i hi
                      by_cases hiA : i ∈ A
                      · simp only [if_pos hiA, Set.mem_Ioi] at hhi
                        exact iff_of_true (Finset.mem_filter.mpr ⟨hi,hhi⟩) hiA
                      · simp only [if_neg hiA, Set.mem_Iic] at hhi
                        exact iff_of_false (fun hm => (not_lt_of_ge hhi) (Finset.mem_filter.mp hm).2) hiA
                    · exact iff_of_false (fun hm => hi (hsub ω hm)) (fun hm => hi (hA hm))
                have hEm : ∀ A : Finset ℕ, A ⊆ Finset.range N → MeasurableSet (E A) := by
                  intro A hA
                  rw [hEeq A hA]
                  exact Finset.measurableSet_biInter _ (fun i _ => (hXm i) (by split_ifs <;> measurability))
                have hMarg : ∀ i, P.real (X i ⁻¹' Set.Iic y) = cdf ν y := by
                  intro i
                  rw [cdf_eq_real, ← hXlaw i, map_measureReal_apply (hXm i) measurableSet_Iic]
                have hMarg' : ∀ i, P.real (X i ⁻¹' Set.Ioi y) = 1 - cdf ν y := by
                  intro i
                  have heqset : X i ⁻¹' Set.Ioi y = (X i ⁻¹' Set.Iic y)ᶜ := by ext ω; simp
                  rw [heqset, measureReal_compl ((hXm i) measurableSet_Iic), probReal_univ, hMarg]
                have hEP : ∀ A : Finset ℕ, A ⊆ Finset.range N →
                    P.real (E A) = (1-cdf ν y)^A.card * (cdf ν y)^(N-A.card) := by
                  intro A hA
                  rw [hEeq A hA, measureReal_def,
                    hXi.measure_inter_preimage_eq_mul (Finset.range N) (fun i _ => by split_ifs <;> measurability),
                    ENNReal.toReal_prod]
                  have hprod : ∀ i ∈ Finset.range N,
                      (P (X i ⁻¹' (if i ∈ A then Set.Ioi y else Set.Iic y))).toReal =
                      if i ∈ A then 1-cdf ν y else cdf ν y := by
                    intro i hi
                    by_cases hiA : i ∈ A
                    · rw [if_pos hiA, if_pos hiA]
                      exact hMarg' i
                    · rw [if_neg hiA, if_neg hiA]
                      exact hMarg i
                  rw [Finset.prod_congr rfl hprod, Finset.prod_ite]
                  have hf : (Finset.range N).filter (fun i => i ∈ A) = A := by ext i; simp; exact fun h => Finset.mem_range.mp (hA h)
                  have hnf : (Finset.range N).filter (fun i => i ∉ A) = Finset.range N \ A := by ext i; simp
                  rw [hf, hnf, Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset hA, Finset.card_range]
                have hUnion : {ω | (T ω).card = j} = ⋃ A ∈ (Finset.range N).powersetCard j, E A := by
                  ext ω
                  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, E]
                  constructor
                  · intro h
                    exact ⟨T ω, ⟨hsub ω,h⟩,rfl⟩
                  · rintro ⟨A,⟨hA,hj⟩,hT⟩
                    simpa only [hT] using hj
                have hdisj : Set.PairwiseDisjoint ((Finset.range N).powersetCard j : Set (Finset ℕ)) E := by
                  intro A hA B hB hAB
                  exact Set.disjoint_left.mpr (fun ω hωA hωB => hAB (hωA.symm.trans hωB))
                have hm : MeasurableSet {ω | (T ω).card = j} := by
                  rw [hUnion]
                  exact Finset.measurableSet_biUnion _ (fun A hA => hEm A (Finset.mem_powersetCard.mp hA).1)
                refine ⟨hm, ?_⟩
                change P.real {ω | (T ω).card = j} = _
                rw [hUnion, measureReal_biUnion_finset hdisj (fun A hA => hEm A (Finset.mem_powersetCard.mp hA).1)]
                have hval : ∀ A ∈ (Finset.range N).powersetCard j,
                    P.real (E A) = (1-cdf ν y)^j * (cdf ν y)^(N-j) := by
                  intro A hA
                  obtain ⟨hA,hcard⟩ := Finset.mem_powersetCard.mp hA
                  rw [hEP A hA, hcard]
                rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
                  Finset.card_powersetCard, Finset.card_range]
                ring
            have hdist : ∀ N k : ℕ, k < N → ∀ y : ℝ,
                P.real {ω | upperOrder (fun i => X i ω) N k ≤ y} =
                  ∑ j ∈ Finset.range (k+1), (N.choose j : ℝ) * (1-cdf ν y)^j * (cdf ν y)^(N-j) := by
              as_aux_lemma =>
                intro N k hk y
                let C : Ω → ℕ := fun ω => ((Finset.range N).filter (fun i => y < X i ω)).card
                have heqset : {ω | upperOrder (fun i => X i ω) N k ≤ y} =
                    ⋃ j ∈ Finset.range (k+1), {ω | C ω = j} := by
                  ext ω
                  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
                  rw [horder _ N k hk]
                  exact ⟨fun h => ⟨C ω,by change C ω ≤ k at h; omega,rfl⟩, fun ⟨j,hj,hC⟩ => by change C ω ≤ k; omega⟩
                rw [heqset, measureReal_biUnion_finset]
                · exact Finset.sum_congr rfl (fun j _ => (hmass N y j).2)
                · intro i hi j hj hij
                  exact Set.disjoint_left.mpr (fun ω hωi hωj => hij (hωi.symm.trans hωj))
                · intro j _
                  exact (hmass N y j).1
            have hgamma : ∀ k : ℕ, ∀ y : ℝ, 0 ≤ y →
                gammaTail k y = ∑ j ∈ Finset.range (k+1), Real.exp (-y) * y^j / (j.factorial:ℝ) := by
              as_aux_lemma =>
                let S : ℕ → ℝ → ℝ := fun k u =>
                  ∑ j ∈ Finset.range (k+1), Real.exp (-u) * u^j / (j.factorial:ℝ)
                have hder : ∀ k : ℕ, ∀ t : ℝ,
                    HasDerivAt (S k) (-Real.exp (-t) * t^k / (k.factorial:ℝ)) t := by
                  intro k
                  induction k with
                  | zero =>
                    intro t
                    simpa [S] using (hasDerivAt_id t).neg.exp
                  | succ k ih =>
                    intro t
                    have hnew : HasDerivAt
                        (fun u : ℝ => Real.exp (-u)*u^(k+1)/((k+1).factorial:ℝ))
                        ((-Real.exp (-t)*t^(k+1) + Real.exp (-t)*((k+1:ℕ):ℝ)*t^k) /
                          ((k+1).factorial:ℝ)) t := by
                      simpa only [Function.comp_def, id_eq, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply,
                        Nat.add_sub_cancel, mul_one, mul_neg_one, mul_assoc] using
                        (((hasDerivAt_id t).neg.exp).mul ((hasDerivAt_id t).pow (k+1))).div_const ((k+1).factorial:ℝ)
                    have hh := (ih t).add hnew
                    have hf : (S k + (fun u : ℝ => Real.exp (-u)*u^(k+1)/((k+1).factorial:ℝ))) = S (k+1) := by
                      funext u
                      exact (Finset.sum_range_succ (fun j => Real.exp (-u)*u^j/(j.factorial:ℝ)) (k+1)).symm
                    rw [hf] at hh
                    apply hh.congr_deriv
                    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                    have hk : (k.factorial:ℝ) ≠ 0 := by positivity
                    have hk1 : (k:ℝ)+1 ≠ 0 := by positivity
                    field_simp
                    ring
                have hSto : ∀ k : ℕ, Tendsto (S k) atTop (𝓝 0) := by
                  intro k
                  have hh : Tendsto (S k) atTop
                      (𝓝 (∑ j ∈ Finset.range (k+1), (0:ℝ))) := by
                    apply tendsto_finsetSum
                    intro j hj
                    simpa only [mul_comm, zero_div] using
                      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial:ℝ)
                  simpa using hh
                intro k y hy
                have hint := integral_Ioi_of_hasDerivAt_of_nonpos'
                  (fun t (_ : t ∈ Set.Ici y) => hder k t)
                  (fun t (ht : t ∈ Set.Ioi y) => show -Real.exp (-t)*t^k/(k.factorial:ℝ) ≤ 0 by
                    have ht0 : 0 ≤ t := hy.trans ht.le
                    have hp := pow_nonneg ht0 k
                    have he := Real.exp_pos (-t)
                    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)) (hSto k)
                simp_rw [neg_mul] at hint
                rw [integral_div, integral_neg, zero_sub] at hint
                dsimp [gammaTail]
                change 1/(k.factorial:ℝ) * (∫ t in Set.Ioi y, Real.exp (-t)*t^k) = S k y
                rw [neg_div] at hint
                have hh : (∫ t in Set.Ioi y, Real.exp (-t)*t^k) / (k.factorial:ℝ) = S k y := neg_injective hint
                simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hh
            intro k x
            let r : ℝ := if x < 0 then (-x)^α else 0
            have hr : 0 ≤ r := by
              dsimp [r]
              split_ifs with hx
              · exact (Real.rpow_pos_of_pos (by linarith : 0 < -x) α).le
              · exact le_rfl
            have htarget : extremeCdf α k x = ∑ j ∈ Finset.range (k+1),
                Real.exp (-r) * r^j / (j.factorial:ℝ) := by
              have hid : -Real.log (reversedWeibull α x) = r := by
                unfold reversedWeibull r
                by_cases hx : x < 0
                · rw [if_pos hx.le, if_pos hx, Real.log_exp, neg_neg]
                · rw [if_neg hx]
                  by_cases hx0 : x = 0
                  · subst x
                    simp [Real.zero_rpow hα.ne']
                  · have hxpos : 0 < x := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)
                    rw [if_neg (not_le_of_gt hxpos), Real.log_one, neg_zero]
              rw [extremeCdf, hid, hgamma k r hr]
            have htailN : Tendsto (fun N : ℕ => (N:ℝ) * (1-cdf ν (endpoint ν + x*a N))) atTop (𝓝 r) := by
              by_cases hx : x < 0
              · simpa only [r, if_pos hx, neg_mul, sub_neg_eq_add] using hscaled (-x) (by linarith)
              · have hh : (fun N : ℕ => (N:ℝ)*(1-cdf ν (endpoint ν+x*a N))) =ᶠ[atTop] (fun _ => 0) := by
                  filter_upwards [eventually_gt_atTop 0] with N hN
                  rw [hege _ (by have := mul_nonneg (le_of_not_gt hx) (hapos N hN).le; linarith), sub_self, mul_zero]
                simpa only [r, if_neg hx] using tendsto_const_nhds.congr' hh.symm
            have hlimit : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (k+1),
                  (N.choose j:ℝ) * (1-cdf ν (endpoint ν+x*a N))^j *
                    (cdf ν (endpoint ν+x*a N))^(N-j)) atTop
                (𝓝 (∑ j ∈ Finset.range (k+1), Real.exp (-r)*r^j/(j.factorial:ℝ))) := by
              apply tendsto_finsetSum
              intro j hj
              simpa only [sub_sub_cancel] using tendsto_choose_mul_pow_of_tendsto_mul_atTop j htailN
            rw [htarget]
            apply hlimit.congr'
            filter_upwards [eventually_gt_atTop k, eventually_gt_atTop 0] with N hNk hN
            have hevent : {ω | (upperOrder (fun i => X i ω) N k - endpoint ν) / extremeScale ν N ≤ x} =
                {ω | upperOrder (fun i => X i ω) N k ≤ endpoint ν + x*a N} := by
              ext ω
              simp only [Set.mem_ofPred_eq]
              rw [div_le_iff₀ (hapos N hN)]
              change (upperOrder (fun i => X i ω) N k - endpoint ν ≤ x*a N ↔
                upperOrder (fun i => X i ω) N k ≤ endpoint ν + x*a N)
              constructor <;> intro hh <;> linarith
            rw [hevent]
            exact (hdist N k hNk _).symm
