-- Prove2me | solution 1 for OpenCategoryPAC.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:55:20.247185+00:00
-- url     : https://prove2.me/submissions/4f1f976c-c72d-40a3-9b92-b5e8e3b9e0cd

import Mathlib
import Definitions.hex_ec.hex_62.Def_OpenCategoryPAC_Basic

open MeasureTheory ProbabilityTheory Filter Topology

namespace OpenCategoryPAC

theorem _root_.solution (μ0 μa μm : Measure ℝ) [IsProbabilityMeasure μ0]
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μm] (α α' : ℝ) (hα0 : 0 < α)
    (hαα' : α ≤ α') (hα'1 : α' ≤ 1)
    (hm : μm = mixture α μ0 μa) (hF0 : Continuous (cdf μ0)) (hFa : Continuous (cdf μa))
    (hadm : IsAdmissible μ0 μm)
    (q ε δ : ℝ) (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε < 1 - q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) (hn : sampleSizeBound α' ε δ < n) :
    sampleLaw μ0 μm n
        {s | ∃ τ : ℝ, IsAlgThreshold α' q s.1 s.2 τ ∧ detectionRate μa τ < 1 - (q + ε)} ≤
      ENNReal.ofReal δ := by
  have mixCDF (t : ℝ) : cdf μm t = (1 - α) * cdf μ0 t + α * cdf μa t := by
    subst μm
    rw [cdf_eq_real, cdf_eq_real, cdf_eq_real]
    simp only [mixture, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top]) (by simp [ENNReal.mul_eq_top]),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal hα0.le]

  have dom (t : ℝ) : (1 - α') * cdf μ0 t + α' * cdf μa t ≤ cdf μm t := by
    have h := hadm t
    rw [mixCDF] at h ⊢
    have hh : cdf μa t ≤ cdf μ0 t := by
      by_contra! hh
      nlinarith [mul_pos hα0 (sub_pos.mpr hh)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hαα') (sub_nonneg.mpr hh)]

  let r := α' / (2-α') * ε
  have hr : (2-α')*r = α'*ε := by
    dsimp [r]
    field_simp [show 2-α' ≠ 0 by linarith]
  refine le_trans (measure_mono (t := {s : (Fin n → ℝ) × (Fin n → ℝ) |
      (∃ t, r < cdf μm t - empCDF s.2 t) ∨ (∃ t, r < empCDF s.1 t - cdf μ0 t)}) ?_) ?_
  · rintro ⟨x,y⟩ ⟨t, ht, hbad⟩
    by_contra hg
    change ¬ ((∃ t, r < cdf μm t - empCDF y t) ∨ (∃ t, r < empCDF x t - cdf μ0 t)) at hg
    push_neg at hg
    have hm' := hg.1 t
    have h0' := mul_le_mul_of_nonneg_left (hg.2 t) (show 0 ≤ 1-α' by linarith)
    have he := ht.2.1
    change (empCDF y t - (1-α')*empCDF x t) / α' ≤ q at he
    have he' := (div_le_iff₀ (show 0 < α' by linarith)).mp he
    have htail : detectionRate μa t = 1 - cdf μa t := by
      rw [cdf_eq_real]
      change μa.real (Set.Ioi t) = 1 - μa.real (Set.Iic t)
      rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    rw [htail] at hbad
    have hpos := mul_pos (show 0 < α' by linarith) (show 0 < cdf μa t - (q+ε) by linarith)
    linarith only [hm', h0', he', hpos, dom t, hr]
  ·
    clear dom hadm hr hq hε1 q
    have hp : 0 < α' := by linarith
    have hrpos : 0 < r := mul_pos (div_pos hp (by linarith)) hε0
    have htail : 2 * Real.exp (-2 * (n : ℝ) * r^2) < 1 - Real.sqrt (1-δ) := by
      let b := 1 - Real.sqrt (1-δ)
      have hb : 0 < b := by
        dsimp [b]
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-δ)]
      have hid : sampleSizeBound α' ε δ * (2*r^2) = Real.log (2/b) := by
        change 1/2 * Real.log (2/b) * (1/ε)^2 * ((2-α')/α')^2 * (2*r^2) = _
        have hcancel : (1/ε) * ((2-α')/α') * r = 1 := by
          dsimp [r]
          field_simp [ne_of_gt hε0, ne_of_gt hp, show 2-α' ≠ 0 by linarith]
        calc _ = Real.log (2/b) * ((1/ε) * ((2-α')/α') * r)^2 := by ring
             _ = _ := by rw [hcancel]; ring
      have hh := mul_lt_mul_of_pos_right hn (show 0 < 2*r^2 by positivity)
      rw [hid] at hh
      have hex := (Real.log_lt_iff_lt_exp (show 0 < 2/b by positivity)).mp hh
      have hp := (div_lt_iff₀ hb).mp hex
      change 2 * Real.exp (-2 * (n:ℝ) * r^2) < b
      rw [show -2 * (n:ℝ) * r^2 = -((n:ℝ)*(2*r^2)) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (div_lt_iff₀ (Real.exp_pos _)).2 (by linarith)
    let law (μ : Measure ℝ) := Measure.pi (fun _ : Fin n => μ)
    let bad (μ : Measure ℝ) : Set (Fin n → ℝ) := {x | r < supDev (empCDF x) (cdf μ)}
    let good (μ : Measure ℝ) := (toMeasurable (law μ) (bad μ))ᶜ
    have meas (μ) : MeasurableSet (good μ) := (measurableSet_toMeasurable _ _).compl
    let z := Real.sqrt (1-δ)
    have hz : 0 ≤ z := Real.sqrt_nonneg _
    have hz1 : z ≤ 1 := by
      dsimp [z]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-δ)]
    have prodStep
        (tail : ∀ μ ∈ [μ0, μm], law μ (bad μ) ≤ ENNReal.ofReal (2*Real.exp (-2*(n:ℝ)*r^2))) :
        sampleLaw μ0 μm n ((good μ0 ×ˢ good μm)ᶜ) ≤ ENNReal.ofReal δ := by
      have lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ∈ [μ0,μm]) :
          ENNReal.ofReal z ≤ law μ (good μ) := by
        haveI : IsProbabilityMeasure (law μ) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
        rw [show good μ = (toMeasurable (law μ) (bad μ))ᶜ by rfl, prob_compl_eq_one_sub (measurableSet_toMeasurable _ _),
          measure_toMeasurable]
        have hle := (tail μ hμ).trans (ENNReal.ofReal_le_ofReal htail.le)
        calc ENNReal.ofReal z = 1 - ENNReal.ofReal (1-z) := by
               rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hz1)]
               congr 1
               ring
             _ ≤ _ := tsub_le_tsub_left hle _
      change (law μ0 |>.prod (law μm)) _ ≤ _
      haveI : IsProbabilityMeasure (law μ0) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
      haveI : IsProbabilityMeasure (law μm) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
      rw [prob_compl_eq_one_sub ((meas μ0).prod (meas μm)), Measure.prod_prod]
      have hlow := mul_le_mul' (lower μ0 (by simp)) (lower μm (by simp))
      apply (tsub_le_tsub_left hlow _).trans
      rw [← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (mul_nonneg hz hz)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1-δ), show z = Real.sqrt (1-δ) by rfl]
    have ads_empCDF_mem {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : 0 ≤ empCDF x t ∧ empCDF x t ≤ 1 := by
      unfold empCDF
      refine ⟨by positivity, ?_⟩
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · rw [div_le_one (by exact_mod_cast h)]
        have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x i ≤ t)
        simp at this; exact_mod_cast this
  
    have pointwise (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : Fin n → ℝ) (t : ℝ) :
        |empCDF x t - cdf μ t| ≤ supDev (empCDF x) (cdf μ) := by
      apply le_ciSup (f := fun u => |empCDF x u - cdf μ u|) _ t
      refine ⟨1, ?_⟩
      rintro _ ⟨u, rfl⟩
      change |empCDF x u - cdf μ u| ≤ 1
      rw [abs_le]
      have hx := ads_empCDF_mem x u
      constructor <;> linarith [cdf_nonneg μ u, cdf_le_one μ u]
    refine le_trans (measure_mono (t := (good μ0 ×ˢ good μm)ᶜ) ?_) (prodStep ?_)
    · intro s hs hgood
      rcases hs with ⟨t, ht⟩ | ⟨t, ht⟩
      · apply hgood.2
        apply subset_toMeasurable (law μm) (bad μm)
        exact ht.trans_le ((le_abs_self _).trans ((abs_sub_comm _ _).le.trans (pointwise μm s.2 t)))
      · apply hgood.1
        apply subset_toMeasurable (law μ0) (bad μ0)
        exact ht.trans_le ((le_abs_self _).trans (pointwise μ0 s.1 t))
    · intro μ hμ
      have hFm : Continuous (cdf μm) := by
        exact ((continuous_const.mul hF0).add (continuous_const.mul hFa)).congr (fun t => (mixCDF t).symm)
      haveI : IsProbabilityMeasure μ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
        rcases hμ with rfl | rfl <;> infer_instance
      have hF : Continuous (cdf μ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hμ
        rcases hμ with rfl | rfl <;> assumption
      clear pointwise prodStep meas hz1 hz mixCDF hm hFm hF0 hFa
      by_cases hlarge : 1 ≤ r
      · have hempty : bad μ = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x
          exact not_lt_of_ge ((ciSup_le (fun t => show |empCDF x t - cdf μ t| ≤ 1 by
            rw [abs_le]
            have hx := ads_empCDF_mem x t
            constructor <;> linarith [cdf_nonneg μ t, cdf_le_one μ t])).trans hlarge)
        simp [hempty]
      · let U := (volume : Measure ℝ).restrict (Set.Icc 0 1)
        have pushCDF : μ.map (cdf μ) = U := by
          dsimp [U]
          apply Measure.ext_of_Iic
          intro t
          rw [Measure.map_apply (monotone_cdf _).measurable measurableSet_Iic,
            Measure.restrict_apply measurableSet_Iic]
          let F : ℝ → ℝ := cdf μ
          change μ (F ⁻¹' Set.Iic t) = _
          have hc : Continuous F := hF
          have hm : Monotone F := monotone_cdf _
          rw [show Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) by
            ext x
            simp [and_left_comm, and_comm, and_assoc], Real.volume_Icc, sub_zero]
          by_cases ht : 1 ≤ t
          · rw [min_eq_right ht, show F ⁻¹' Set.Iic t = Set.univ from
                Set.eq_univ_of_forall (fun x => (cdf_le_one _ x).trans ht)]
            simp
          rw [min_eq_left (le_of_not_ge ht)]
          let S := F ⁻¹' Set.Iic t
          obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt (lt_of_not_ge ht)).exists
          have hbd : BddAbove S := ⟨b, fun x hx => le_of_not_gt fun h =>
            (not_lt_of_ge (show F x ≤ t from hx)) (hb.trans_le (hm h.le))⟩
          rcases S.eq_empty_or_nonempty with he | hn
          · have hnpos : t ≤ 0 := by
              by_contra! hp
              obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hp).exists
              have haS : a ∈ S := ha.le
              simpa [he] using haS
            change μ S = _
            simp [he, hnpos]
          have hmax : sSup S ∈ S := (isLUB_csSup hn hbd).mem_of_isClosed hn (isClosed_Iic.preimage hc)
          have hs : S = Set.Iic (sSup S) := Set.ext fun x =>
            ⟨fun hx => le_csSup hbd hx, fun hx => (hm hx).trans hmax⟩
          have heq : F (sSup S) = t := by
            apply le_antisymm hmax
            by_contra! h
            have hnhood := hc.continuousAt.eventually_lt_const h
            have hright : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), sSup S < x := self_mem_nhdsWithin
            have hevent : ∀ᶠ x in nhdsWithin (sSup S) (Set.Ioi (sSup S)), F x < t :=
              nhdsWithin_le_nhds hnhood
            obtain ⟨x, hlt, hx⟩ := (Filter.Eventually.and hright hevent).exists
            exact hlt.not_ge (le_csSup hbd (show x ∈ S from hx.le))
          change μ S = _
          rw [hs, ← ofReal_cdf, ← heq]
        let T (x : Fin n → ℝ) (i : Fin n) := cdf μ (x i)
        have hT : Measurable T := measurable_pi_lambda _ (fun i => hF.measurable.comp (measurable_pi_apply i))
        have pushT : (law μ).map T = law U := by
          change (Measure.pi _).map (fun x i => cdf μ (x i)) = Measure.pi _
          rw [Measure.pi_map_pi (fun i : Fin n => hF.measurable.aemeasurable)]
          simp_rw [pushCDF]
        let uniformBad : Set (Fin n → ℝ) :=
          {u | ∃ v ∈ Set.Icc (0 : ℝ) 1, r < |empCDF u v - v|}
        have inclusion : bad μ ⊆ T ⁻¹' uniformBad := by
          intro x hx
          by_contra hnU
          have goodU (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : |empCDF (T x) v - v| ≤ r :=
            le_of_not_gt (fun h => hnU ⟨v, hv, h⟩)
          change r < supDev (empCDF x) (cdf μ) at hx
          apply (not_le_of_gt hx)
          apply ciSup_le
          intro t
          have upper := (abs_le.mp (goodU _ ⟨cdf_nonneg μ t, cdf_le_one μ t⟩)).2
          have compCount {y z : Fin n → ℝ} {a b : ℝ} (h : ∀ i, y i ≤ a → z i ≤ b) :
              empCDF y a ≤ empCDF z b := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
            have hs : (Finset.univ.filter fun i => y i ≤ a) ⊆ (Finset.univ.filter fun i => z i ≤ b) := by
              intro i hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
            exact_mod_cast Finset.card_le_card hs
          apply abs_le.mpr
          constructor
          · by_contra! hf
            let v := (empCDF x t + r + cdf μ t) / 2
            have hv : v < cdf μ t := by dsimp [v]; linarith
            have hv0 : 0 ≤ v := by dsimp [v]; linarith [(ads_empCDF_mem x t).1, cdf_nonneg μ t]
            have hh := (abs_le.mp (goodU v ⟨hv0, hv.le.trans (cdf_le_one μ t)⟩)).1
            have hc : empCDF (T x) v ≤ empCDF x t := compCount (fun i hi =>
              le_of_not_gt (fun ht => (not_le_of_gt hv) (((monotone_cdf μ) ht.le).trans hi)))
            dsimp [v] at hh
            linarith
          · have hc : empCDF x t ≤ empCDF (T x) (cdf μ t) :=
              compCount (fun i hi => monotone_cdf μ hi)
            linarith
        apply (measure_mono (inclusion.trans (Set.preimage_mono (subset_toMeasurable (law U) uniformBad)))).trans
        rw [← Measure.map_apply hT (measurableSet_toMeasurable _ _), pushT, measure_toMeasurable]
        let crossings : Set (Fin n → ℝ) := {u | ∃ k : Fin (n+1),
          (0 < (k : ℝ)/n - r ∧ k.val ≤ (Finset.univ.filter (fun i => u i < (k : ℝ)/n - r)).card) ∨
          ((k : ℝ)/n + r < 1 ∧ (Finset.univ.filter (fun i => u i ≤ (k : ℝ)/n + r)).card ≤ k.val)}
        have finiteCross : uniformBad ⊆ crossings := by
          rintro u ⟨v, hv, hvbad⟩
          let s := Finset.univ.filter (fun i => u i ≤ v)
          let k : Fin (n+1) := ⟨s.card, Nat.lt_succ_of_le (by
            simpa [s] using Finset.card_filter_le Finset.univ (fun i => u i ≤ v))⟩
          change ∃ k : Fin (n+1), _ 
          refine ⟨k, ?_⟩
          change r < |(k.val : ℝ)/n - v| at hvbad
          rcases lt_abs.mp hvbad with h | h
          · left
            have hlt : v < (k.val : ℝ)/n-r := by linarith
            refine ⟨hv.1.trans_lt hlt, Finset.card_le_card (s := s) ?_⟩
            intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_lt hlt⟩
          · right
            have hlt : (k.val : ℝ)/n+r < v := by linarith
            refine ⟨hlt.trans_le hv.2, Finset.card_le_card (t := s) ?_⟩
            intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans hlt.le⟩
        apply (measure_mono finiteCross).trans
        let R (u : Fin n → ℝ) (i : Fin n) := 1 - u i
        let up : Set (Fin n → ℝ) := {u | ∃ k : Fin (n+1),
          0 < (k : ℝ)/n - r ∧ k.val ≤ (Finset.univ.filter (fun i => u i < (k : ℝ)/n - r)).card}
        have hn0 : (n : ℝ) ≠ 0 := by
          intro he
          rw [he] at htail
          simp at htail
          linarith [Real.sqrt_nonneg (1-δ)]
        have reflIncl : crossings ⊆ up ∪ R ⁻¹' up := by
          rintro u ⟨k, hk | ⟨hv, hk⟩⟩
          · exact Or.inl ⟨k, hk⟩
          · let j : Fin (n+1) := ⟨n-k.val, by omega⟩
            have hkn : k.val ≤ n := by omega
            have hj : (j.val : ℝ)/n-r = 1-((k.val : ℝ)/n+r) := by
              change ((n-k.val : ℕ) : ℝ)/n-r = _
              rw [Nat.cast_sub hkn, sub_div, div_self hn0]
              ring
            apply Or.inr
            refine ⟨j, by rw [hj]; linarith, ?_⟩
            rw [hj]
            have hf : (Finset.univ.filter fun i => R u i < 1-((k.val : ℝ)/n+r)) =
                Finset.univ.filter (fun i => ¬u i ≤ (k.val : ℝ)/n+r) := by
              ext i
              simp [R]
            rw [hf]
            have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (fun i => u i ≤ (k.val : ℝ)/n+r)
            simp only [Finset.card_univ, Fintype.card_fin] at hc
            change n - k.val ≤ _
            omega
        have hR : Measurable R := measurable_pi_lambda _ (fun i => measurable_const.sub (measurable_pi_apply i))
        have refr : U.map (fun x : ℝ => 1-x) = U := by
          have hp := (volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)
          ext s hs
          rw [Measure.map_apply hp.measurable hs]
          unfold U
          rw [Measure.restrict_apply (hp.measurable hs), Measure.restrict_apply hs]
          have he : (fun x : ℝ => 1-x) ⁻¹' Set.Icc 0 1 = Set.Icc 0 1 := by
            ext x
            change (0 ≤ 1-x ∧ 1-x ≤ 1) ↔ _
            constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
          rw [← he, ← Set.preimage_inter, ← Measure.map_apply hp.measurable (hs.inter measurableSet_Icc), hp.map_eq, he]
        have reflLaw : (law U).map R = law U := by
          change (Measure.pi _).map (fun u i => 1-u i) = Measure.pi _
          have hmeas : Measurable (fun x : ℝ => 1-x) := measurable_const.sub measurable_id
          rw [Measure.pi_map_pi (fun _ : Fin n => hmeas.aemeasurable)]
          simp_rw [refr]
        have reflected : law U (R ⁻¹' up) ≤ law U up := by
          apply (measure_mono (Set.preimage_mono (subset_toMeasurable (law U) up))).trans
          rw [← Measure.map_apply hR (measurableSet_toMeasurable _ _), reflLaw, measure_toMeasurable]
        apply (measure_mono reflIncl).trans
        apply (measure_union_le _ _).trans
        suffices hOne : law U up ≤ ENNReal.ofReal (Real.exp (-2*(n:ℝ)*r^2)) by
          rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
          exact add_le_add hOne (reflected.trans hOne)
        classical
        let tilted (l : ENNReal) := U + l • Measure.dirac (0 : ℝ)
        have boxMass (q b : ENNReal) (s : Fin n → Set ℝ)
            (hq : ∀ i, 0 ∈ s i → U (s i) = q) [SigmaFinite (tilted (q*b))] :
            law (tilted (q*b)) (Set.univ.pi s) =
              (1+b)^(Finset.univ.filter (fun i => 0 ∈ s i)).card * law U (Set.univ.pi s) := by
          classical
          change Measure.pi _ _ = _ * Measure.pi _ _
          rw [Measure.pi_pi, Measure.pi_pi]
          have factor (i : Fin n) : tilted (q*b) (s i) =
              (if 0 ∈ s i then 1+b else 1) * U (s i) := by
            simp only [tilted, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply]
            by_cases hi : 0 ∈ s i
            · simp [hi, hq i hi, Set.indicator, add_mul, mul_add, mul_comm]
            · simp [hi, Set.indicator]
          simp_rw [factor]
          rw [Finset.prod_mul_distrib, Finset.prod_ite]
          simp
        let q (j : Fin (n+1)) : ℝ := (j.val : ℝ)/n-r
        let pattern (k : Fin (n+1)) (v : ℝ) :=
          Finset.univ.filter (fun j : Fin (n+1) => k ≤ j ∧ v < q j)
        let J := Fin (n+1) × (Fin n → Finset (Fin (n+1)))
        let cell (c : J) := Set.univ.pi (fun i => {v : ℝ | pattern c.1 v = c.2 i})
        let count (c : J) (j : Fin (n+1)) := (Finset.univ.filter (fun i => j ∈ c.2 i)).card
        let active := Finset.univ.filter (fun c : J => 0 < q c.1 ∧ c.1.val ≤ count c c.1 ∧
          ∀ j > c.1, count c j < j.val)
        have counts {c : J} {u} (hu : u ∈ cell c) {j} (hj : c.1 ≤ j) :
            count c j = (Finset.univ.filter (fun i => u i < q j)).card := by
          unfold count
          congr 1
          ext i
          have hi : pattern c.1 (u i) = c.2 i := hu i trivial
          simp [← hi, pattern, hj]
        have qmono : Monotone q := fun a b h => sub_le_sub_right
          (div_le_div_of_nonneg_right (by exact_mod_cast h : (a.val : ℝ) ≤ b.val) (by positivity)) _
        have cover : up = ⋃ c ∈ active, cell c := by
          ext u
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨j, hj⟩
            let S := Finset.univ.filter (fun k : Fin (n+1) => 0 < q k ∧
              k.val ≤ (Finset.univ.filter (fun i => u i < q k)).card)
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            let k := S.max' ⟨_, hjS⟩
            have hk := (Finset.mem_filter.mp (S.max'_mem ⟨_,hjS⟩)).2
            let c : J := (k, fun i => pattern k (u i))
            have hc : u ∈ cell c := fun i _ => rfl
            refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.1, ?_, ?_⟩, hc⟩
            · rw [counts hc le_rfl]
              exact hk.2
            · intro j hj
              rw [counts hc hj.le]
              by_contra! h
              have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hk.1.trans_le (qmono hj.le), h⟩
              exact hj.not_ge (S.le_max' j hmem)
          · rintro ⟨c, hca, hc⟩
            have ha := (Finset.mem_filter.mp hca).2
            exact ⟨c.1, ha.1, (counts hc le_rfl) ▸ ha.2.1⟩
        have disj : (active : Set J).PairwiseDisjoint cell := by
          intro a ha b hb hab
          apply Set.disjoint_left.mpr
          intro u ua ub
          have A := (Finset.mem_filter.mp ha).2
          have B := (Finset.mem_filter.mp hb).2
          rcases lt_trichotomy a.1 b.1 with h | h | h
          · have v := A.2.2 _ h
            rw [counts ua h.le, ← counts ub le_rfl] at v
            exact v.not_ge B.2.1
          · apply hab
            apply Prod.ext h
            funext i
            exact (show pattern a.1 (u i) = a.2 i from ua i trivial).symm.trans
              ((congrArg (fun k => pattern k (u i)) h).trans (ub i trivial))
          · have v := B.2.2 _ h
            rw [counts ub h.le, ← counts ua le_rfl] at v
            exact v.not_ge A.2.1
        have mcell (c : J) : MeasurableSet (cell c) := by
          apply MeasurableSet.univ_pi
          intro i
          have hm : Measurable (pattern c.1) := by
            apply measurable_finset_iff.mpr
            intro j
            by_cases h : c.1 ≤ j
            · simpa only [pattern, Finset.mem_filter, Finset.mem_univ, true_and, h] using
                (measurableSet_setOfPred.mp (measurableSet_Iio : MeasurableSet (Set.Iio (q j))))
            · simp [pattern, h, measurable_const]
          exact hm (measurableSet_singleton _)
        have zeroPattern {k : Fin (n+1)} (hk : 0 < q k) (v : ℝ) :
            pattern k v = pattern k 0 ↔ v < q k := by
          constructor
          · intro h
            have hh : k ∈ pattern k 0 := by simp [pattern, hk]
            rw [← h] at hh
            exact (Finset.mem_filter.mp hh).2.2
          · intro h
            ext j
            by_cases hj : k ≤ j
            · simp [pattern, hj, h.trans_le (qmono hj), hk.trans_le (qmono hj)]
            · simp [pattern, hj]
        let B := ENNReal.ofReal (Real.exp (-2*(n:ℝ)*r^2))
        suffices tiltExists : ∃ l : ENNReal, l ≠ ⊤ ∧ ∀ k, 0 < q k →
            (1+l)^n ≤ B * (1+l/ENNReal.ofReal (q k))^k.val by
          obtain ⟨l, hl, hscalar⟩ := tiltExists
          haveI : IsFiniteMeasure (tilted l) := ⟨by simp [tilted, hl, U, Real.volume_Icc, lt_top_iff_ne_top]⟩
          have comparison (c : J) (hc : c ∈ active) :
              (1+l)^n * law U (cell c) ≤ B * law (tilted l) (cell c) := by
            rcases (cell c).eq_empty_or_nonempty with he | ⟨u, hu⟩
            · simp [he]
            have ha := (Finset.mem_filter.mp hc).2
            let Q := ENNReal.ofReal (q c.1)
            have hQ : Q ≠ 0 := (ENNReal.ofReal_pos.mpr ha.1).ne'
            have hcancel : Q * (l/Q) = l := ENNReal.mul_div_cancel hQ ENNReal.ofReal_ne_top
            haveI : SigmaFinite (tilted (Q * (l/Q))) := by rw [hcancel]; infer_instance
            let side (i : Fin n) := {v : ℝ | pattern c.1 v = c.2 i}
            have first (i) (hi : 0 ∈ side i) : side i = Set.Iio (q c.1) := by
              ext v
              change (pattern c.1 v = c.2 i) ↔ _
              rw [← (show pattern c.1 0 = c.2 i from hi)]
              exact zeroPattern ha.1 v
            have mass (i) (hi : 0 ∈ side i) : U (side i) = Q := by
              have hk : c.1.val ≤ n := Nat.lt_succ_iff.mp c.1.isLt
              have hle : q c.1 ≤ 1 := by
                dsimp [q]
                have := (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg n) (Ne.symm hn0))).2
                  (show (c.1.val : ℝ) ≤ n by exact_mod_cast hk)
                linarith
              rw [first i hi, Measure.restrict_apply measurableSet_Iio]
              rw [show Set.Iio (q c.1) ∩ Set.Icc 0 1 = Set.Ico 0 (q c.1) by
                ext v
                change (v < _ ∧ 0 ≤ v ∧ v ≤ 1) ↔ 0 ≤ v ∧ v < _
                exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hle⟩⟩,
                Real.volume_Ico, sub_zero]
            have hb := boxMass Q (l/Q) side mass
            rw [hcancel] at hb
            have he : (Finset.univ.filter (fun i => 0 ∈ side i)).card = count c c.1 := by
              rw [counts hu le_rfl]
              congr 1
              ext i
              have hi : pattern c.1 (u i) = c.2 i := hu i trivial
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change (pattern c.1 0 = c.2 i) ↔ _
              rw [← hi, eq_comm]
              exact zeroPattern ha.1 _
            have hb2 : law (tilted l) (cell c) = (1+l/Q)^(count c c.1) * law U (cell c) := by
              rw [← he]
              convert! hb using 1 <;> congr! 8
            rw [hb2, ← mul_assoc]
            apply mul_le_mul_left
            exact (hscalar _ ha.1).trans (mul_le_mul_right (pow_le_pow_right₀ (by simp) ha.2.1) B)
          have hs := Finset.sum_le_sum comparison
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← measure_biUnion_finset disj (fun c _ => mcell c),
            ← measure_biUnion_finset disj (fun c _ => mcell c), ← cover] at hs
          have huniv : law (tilted l) Set.univ = (1+l)^n := by
            simp [law, Measure.pi_univ, tilted, U, Real.volume_Icc]
          have hh := hs.trans (mul_le_mul_right (measure_mono (Set.subset_univ up)) B)
          rw [huniv, mul_comm ((1+l)^n)] at hh
          exact (ENNReal.mul_le_mul_iff_left (by positivity) (ENNReal.pow_ne_top (by simp [hl]))).mp hh
        have hr1 : r < 1 := lt_of_not_ge hlarge
        let w (x : ℝ) := x*(1-x)
        let D (x : ℝ) := Real.exp (-r + w x * Real.log ((x+r)*(1-x)) -
          (1-x)*(x*Real.log x)) - (1-r-x)^(w x)
        have contD : ContinuousOn D (Set.Icc 0 (1-r)) := by
          intro x hx
          have h1 : 0 < 1-x := by linarith [hx.2]
          have h2 : 0 < x+r := by linarith [hx.1]
          have h3 : 1-r-x ≠ 0 ∨ 0 < w x := by
            by_cases he : 1-r-x = 0
            · exact Or.inr (mul_pos (by linarith) h1)
            · exact Or.inl he
          apply ContinuousAt.continuousWithinAt
          dsimp only [D]
          apply ContinuousAt.sub
          · apply ContinuousAt.rexp
            apply ContinuousAt.sub
            · apply ContinuousAt.add continuousAt_const
              apply ContinuousAt.mul (by dsimp [w]; fun_prop)
              exact ContinuousAt.log (by fun_prop) (mul_pos h2 h1).ne'
            · exact (continuousAt_const.sub continuousAt_id).mul Real.continuous_mul_log.continuousAt
          · exact ContinuousAt.rpow (by fun_prop) (by dsimp [w]; fun_prop) h3
        have leftD : D 0 < 0 := by simpa [D,w] using (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hrpos))
        have rightD : 0 < D (1-r) := by
          have hp : 0 < w (1-r) := mul_pos (by linarith) (by linarith)
          simp [D, Real.zero_rpow hp.ne', Real.exp_pos]
        obtain ⟨a, haI, hDa⟩ := intermediate_value_Icc (by linarith : 0 ≤ 1-r) contD
          (show 0 ∈ Set.Icc (D 0) (D (1-r)) from ⟨leftD.le,rightD.le⟩)
        have ha : 0 < a := lt_of_le_of_ne haI.1 (by rintro rfl; linarith)
        have har : a < 1-r := lt_of_le_of_ne haI.2 (by rintro rfl; linarith)
        have h1 : 0 < 1-a := by linarith
        have h2 : 0 < 1-a-r := by linarith
        have hp : 0 < a+r := by positivity
        let l := r/(1-a-r)
        have hl : 0 < l := div_pos hrpos h2
        have harg : 1+l/a = ((a+r)*(1-a))/(a*(1-a-r)) := by
          dsimp [l]; field_simp; ring
        have crit : Real.log (1+l/a) = r/(a*(1-a)) := by
          dsimp only [D] at hDa
          rw [Real.rpow_def_of_pos (by linarith : 0 < 1-r-a), sub_eq_zero, Real.exp_eq_exp] at hDa
          rw [harg, Real.log_div (mul_pos hp h1).ne' (mul_pos ha h2).ne',
            Real.log_mul ha.ne' h2.ne', eq_div_iff (mul_pos ha h1).ne']
          dsimp [w] at hDa
          rw [show 1-r-a = 1-a-r by ring] at hDa
          linarith only [hDa]
        let H (x : ℝ) := (x+r)*Real.log (1+l/x) - Real.log (1+l)
        let A (x : ℝ) := x*(x+l)/l * Real.log (1+l/x) - x
        have dlog (x : ℝ) (hx : 0 < x) :
            HasDerivAt (fun y : ℝ => Real.log (1+l/y)) (-l/(x*(x+l))) x := by
          have hx' := hx.ne'
          have hx2 : 0 < x+l := by positivity
          have hh := ((hasDerivAt_const x (1:ℝ)).add
            ((hasDerivAt_const x l).div (hasDerivAt_id x) hx')).log
            (show 1+l/x ≠ 0 by positivity)
          convert! hh using 1 <;> dsimp <;> field_simp <;> ring
        have dA (x : ℝ) (hx : 0 < x) : HasDerivAt A
            (((2*x+l)/l)*Real.log (1+l/x)-2) x := by
          have hd := (((((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const l)).div_const l).mul
            (dlog x hx)).sub (hasDerivAt_id x))
          have hx2 : 0 < x+l := by positivity
          convert! hd using 1 <;> dsimp [A] <;> field_simp <;> ring
        have dH (x : ℝ) (hx : 0 < x) : HasDerivAt H
            ((A x-r)*(l/(x*(x+l)))) x := by
          have hd := (((hasDerivAt_id x).add_const r).mul (dlog x hx)).sub_const (Real.log (1+l))
          have hx2 : 0 < x+l := by positivity
          convert! hd using 1 <;> dsimp [H,A] <;> field_simp <;> ring
        have monoA : MonotoneOn A (Set.Ioi 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx => (dA x hx).continuousAt.continuousWithinAt)
            (fun x hx => (dA x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          intro x hx
          have hx : 0 < x := interior_subset hx
          rw [(dA x hx).deriv]
          have h := Real.le_log_one_add_of_nonneg (div_pos hl hx).le
          have e : ((2*x+l)/l)*(2*(l/x)/(l/x+2)) = 2 := by field_simp; ring
          have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (2*x+l)/l by positivity)
          linarith only [e,h']
        have eqA : A a = r := by
          dsimp only [A]
          rw [crit]
          dsimp [l]
          field_simp
          ring
        have minH (x : ℝ) (hx : 0 < x) : H a ≤ H x := by
          rcases le_total a x with h | h
          · apply monotoneOn_of_deriv_nonneg (convex_Icc a x)
              (fun t ht => (dH t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
              (fun t ht => (dH t (ha.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt) ?_ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
            intro t ht
            have ht' := interior_subset ht
            have hpos := ha.trans_le ht'.1
            rw [(dH t hpos).deriv]
            apply mul_nonneg _ (by positivity)
            exact sub_nonneg.mpr (eqA ▸ monoA ha hpos ht'.1)
          · apply antitoneOn_of_deriv_nonpos (convex_Icc x a)
              (fun t ht => (dH t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
              (fun t ht => (dH t (hx.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt) ?_ (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
            intro t ht
            have ht' := interior_subset ht
            have hpos := hx.trans_le ht'.1
            rw [(dH t hpos).deriv]
            apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
            exact sub_nonpos.mpr (eqA ▸ monoA hpos ha ht'.2)
        let p := a+r
        have hp1 : 0 < 1-p := h2.trans_le (by dsimp [p]; linarith)
        let K (x : ℝ) := p*(Real.log p - Real.log x) +
          (1-p)*(Real.log (1-p)-Real.log (1-x)) - 2*(p-x)^2
        have dK (x : ℝ) (hx : 0 < x) (hx1 : 0 < 1-x) : HasDerivAt K
            ((x-p)*(2*x-1)^2/(x*(1-x))) x := by
          have hi := hasDerivAt_id x
          have hd := (((hi.log hx.ne').const_sub (Real.log p)).const_mul p).add
            (((((hi.const_sub 1).log hx1.ne').const_sub (Real.log (1-p)))).const_mul (1-p))
          have h := hd.sub (((hi.const_sub p).pow 2).const_mul 2)
          convert! h using 1 <;> dsimp [K] <;> field_simp <;> ring
        have hap : a ≤ p := by dsimp [p]; linarith
        have antiK : AntitoneOn K (Set.Icc a p) := by
          let derivK (x : ℝ) (hx : x ∈ Set.Icc a p) := dK x (ha.trans_le hx.1) (by linarith [hx.2])
          apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (fun x hx => (derivK x hx).continuousAt.continuousWithinAt)
            (fun x hx => (derivK x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          intro x hx
          have hm := interior_subset hx
          rw [(derivK x hm).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm.2) (sq_nonneg _))
            (mul_nonneg (ha.le.trans hm.1) (by linarith [hm.2]))
        have pin := antiK (Set.left_mem_Icc.mpr hap) (Set.right_mem_Icc.mpr hap) hap
        have hL : 1+l = (1-a)/(1-p) := by rw [show 1-p = 1-a-r by dsimp [p]; ring]; dsimp [l]; field_simp; ring
        have atMin : 2*r^2 ≤ H a := by
          dsimp only [H]
          rw [harg, hL, Real.log_div (mul_pos hp h1).ne' (mul_pos ha h2).ne',
            Real.log_mul hp.ne' h1.ne', Real.log_mul ha.ne' h2.ne',
            Real.log_div h1.ne' hp1.ne', show 1-a-r = 1-p by dsimp [p]; ring]
          dsimp only [K] at pin
          rw [show a+r = p from rfl, show r = p-a by dsimp [p]; ring]
          linarith only [pin]
        refine ⟨ENNReal.ofReal l, ENNReal.ofReal_ne_top, ?_⟩
        intro k hk
        have hreal := atMin.trans (minH (q k) hk)
        have he : (q k+r)*(n:ℝ) = k.val := by dsimp [q]; field_simp; ring
        have hg := mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg n)
        dsimp only [H] at hg
        have hlog : (n:ℝ)*Real.log (1+l) ≤ -2*(n:ℝ)*r^2 + (k.val : ℝ)*Real.log (1+l/q k) := by
          rw [← he]
          linarith only [hg]
        have hx := Real.exp_le_exp.mpr hlog
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by positivity),
          Real.exp_log (by positivity)] at hx
        have hbound := ENNReal.ofReal_le_ofReal hx
        simpa only [B, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity : 0 ≤ 1+l),
          ENNReal.ofReal_pow (by positivity : 0 ≤ 1+l/q k), ENNReal.ofReal_add zero_le_one hl.le,
          ENNReal.ofReal_add zero_le_one (div_pos hl hk).le, ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hk] using hbound

end OpenCategoryPAC
