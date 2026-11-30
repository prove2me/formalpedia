-- Prove2me | solution 1 for FoundationsML.MultiClass.glivenko_cantelli_of_envelope_and_levy_distance_uniform_as
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:08:18.138419+00:00
-- url     : https://prove2.me/submissions/085ab107-c226-4cf2-94b2-e7c0425aaf5e

import Mathlib
import Theorems.hex_e2.hex_36.Thm_FoundationsML_MultiClass_glivenko_cantelli_truncations_iff_levy_distance_uniform_as

open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace KPT8Aux

noncomputable def LevD (G H : ℝ → ℝ) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}

lemma LevD_shift (G H : ℝ → ℝ) (c : ℝ) :
    LevD (fun y => G (y + c)) (fun y => H (y + c)) = LevD G H := by
  unfold LevD
  congr 1
  ext ε
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun y => ?_⟩
    have := h (y - c)
    simp only [sub_add_cancel, show y - c + ε + c = y + ε by ring] at this
    exact this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun y => ?_⟩
    have := h (y + c)
    simp only [show y + c + ε = y + ε + c by ring] at this
    exact this

lemma slln_coord {S : Type} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (T : S → ℝ) (hTm : Measurable T) (hTi : Integrable T P) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ i : Fin n, T (ω i)) atTop (𝓝 (∫ x, T x ∂P)) := by
  set μ := Measure.infinitePi fun _ : ℕ => P with hμ
  have hev : ∀ i : ℕ, μ.map (fun ω => ω i) = P := fun i =>
    Measure.infinitePi_map_eval (fun _ : ℕ => P) i
  have hmap : ∀ i : ℕ, μ.map (fun ω => T (ω i)) = P.map T := fun i => by
    rw [← hev i, Measure.map_map hTm (measurable_pi_apply i)]; rfl
  have hX := iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => T) (fun _ => hTm)
  have hint0 : Integrable (fun ω : ℕ → S => T (ω 0)) μ := by
    have : Integrable T (μ.map (fun ω => ω 0)) := by rw [hev 0]; exact hTi
    exact this.comp_measurable (measurable_pi_apply 0)
  have h := strong_law_ae_real (fun i (ω : ℕ → S) => T (ω i)) hint0
    (fun i j hij => hX.indepFun hij)
    (fun i => ⟨(hTm.comp (measurable_pi_apply i)).aemeasurable,
      (hTm.comp (measurable_pi_apply 0)).aemeasurable, by rw [hmap i, hmap 0]⟩)
  have hE : ∫ ω, T (ω 0) ∂μ = ∫ x, T x ∂P := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hTm.aestronglyMeasurable, hev 0]
  filter_upwards [h] with ω hω
  have hω' : Tendsto (fun n : ℕ => (∑ i ∈ range n, T (ω i)) / n) atTop
      (𝓝 (∫ ω, T (ω 0) ∂μ)) := hω
  rw [hE] at hω'
  refine hω'.congr fun n => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T (ω i)) n]; ring

lemma clip_sub_le (u M : ℝ) :
    |u - max (-M) (min M u)| ≤ max (|u| - M) 0 := by
  have h1 := le_max_right (|u| - M) 0
  have h2 := le_max_left (|u| - M) 0
  rcases le_total u M with hM | hM
  · rcases le_total (-M) u with hm | hm
    · rw [min_eq_right hM, max_eq_right hm, sub_self, abs_zero]; exact h1
    · rw [min_eq_right hM, max_eq_left hm]
      have : |u| = -u := abs_of_nonpos (by linarith [hm, hM])
      rw [abs_le]; constructor <;> linarith
  · rw [min_eq_left hM]
    rcases le_total (-M) M with hm | hm
    · rw [max_eq_right hm]
      have : |u| = u := abs_of_nonneg (by linarith)
      rw [abs_le]; constructor <;> linarith
    · rw [max_eq_left hm]
      rw [abs_le]; constructor <;> linarith [le_abs_self u, neg_abs_le u]

end KPT8Aux

open KPT8Aux

theorem solution {S ι : Type} [MeasurableSpace S] [Countable ι] [Nonempty ι]
    (P : Measure S) [IsProbabilityMeasure P] (F : ι → S → ℝ) (hFm : ∀ j, Measurable (F j))
    (E : S → ℝ) (hEm : Measurable E) (hEi : Integrable E P)
    (hE : ∀ j x, |F j x - ∫ y, F j y ∂P| ≤ E x) :
    let Lev : (ℝ → ℝ) → (ℝ → ℝ) → ℝ := fun G H =>
      sInf {ε : ℝ | 0 < ε ∧ ∀ y, G y ≤ H (y + ε) + ε ∧ H y ≤ G (y + ε) + ε}
    (∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, Lev
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | F j x ≤ y}).toReal)) atTop (𝓝 0)) →
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι,
        |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P|) atTop (𝓝 0) := by
  intro Lev hLev
  set c : ι → ℝ := fun j => ∫ y, F j y ∂P with hc
  let G : ι → S → ℝ := fun j x => F j x - c j
  have hGm : ∀ j, Measurable (G j) := fun j => (hFm j).sub_const _
  have hGE : ∀ j x, |G j x| ≤ E x := hE
  have hE0 : ∀ x, 0 ≤ E x := fun x => (abs_nonneg _).trans (hE (Classical.arbitrary ι) x)
  have hFi : ∀ j, Integrable (F j) P := fun j =>
    (hEi.add (integrable_const |c j|)).mono' (hFm j).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        have h1 := hE j x
        have h2 := abs_sub_abs_le_abs_sub (F j x) (c j)
        simp only [Pi.add_apply]; linarith)
  have hGi : ∀ j, Integrable (G j) P := fun j => (hFi j).sub (integrable_const _)
  have hG0 : ∀ j, ∫ x, G j x ∂P = 0 := fun j => by
    simp only [G]
    rw [integral_sub (hFi j) (integrable_const _), integral_const, probReal_univ, one_smul]
    simp [hc]
  -- condition (4.1) for the centred class
  have h41 : Tendsto (fun K : ℝ => ⨆ j : ι, (P {x | K ≤ |G j x|}).toReal) atTop (𝓝 0) := by
    have hlim : Tendsto (fun K : ℝ => (∫ x, E x ∂P) / K) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun K => Real.iSup_nonneg fun j => ENNReal.toReal_nonneg)
      ((eventually_gt_atTop 0).mono fun K hK => ciSup_le fun j => ?_)
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hE0) hEi K
    rw [measureReal_def] at hm
    calc (P {x | K ≤ |G j x|}).toReal ≤ (P {x | K ≤ E x}).toReal :=
          ENNReal.toReal_mono (measure_ne_top _ _)
            (measure_mono fun x hx => le_trans hx (hGE j x))
      _ ≤ (∫ x, E x ∂P) / K := by rw [le_div_iff₀ hK, mul_comm]; exact hm
  have h7 := FoundationsML.MultiClass.glivenko_cantelli_truncations_iff_levy_distance_uniform_as
    P G hGm h41
  dsimp only at h7
  have hLevG : ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => P),
      Tendsto (fun n : ℕ => ⨆ j : ι, LevD
        (fun y => (1 / (n : ℝ)) * ((Finset.univ.filter fun i : Fin n => G j (ω i) ≤ y).card : ℝ))
        (fun y => (P {x | G j x ≤ y}).toReal)) atTop (𝓝 0) := by
    filter_upwards [hLev] with ω hω
    refine hω.congr fun n => iSup_congr fun j => ?_
    change LevD (fun y => (1 / (n : ℝ)) *
        ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
      (fun y => (P {x | F j x ≤ y}).toReal) = _
    rw [← LevD_shift (fun y => (1 / (n : ℝ)) *
        ((Finset.univ.filter fun i : Fin n => F j (ω i) ≤ y).card : ℝ))
      (fun y => (P {x | F j x ≤ y}).toReal) (c j)]
    congr 1 <;> funext y <;> simp only [G, sub_le_iff_le_add]
  have hGC := h7.2 hLevG
  -- truncation tails of the envelope
  let T : ℕ → S → ℝ := fun M x => max (E x - ((M : ℝ) + 1)) 0
  have hTm : ∀ M, Measurable (T M) := fun M => (hEm.sub_const _).max measurable_const
  have hTle : ∀ M x, ‖T M x‖ ≤ E x := fun M x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by have : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
                     linarith) (hE0 x)
  have hTi : ∀ M, Integrable (T M) P := fun M =>
    hEi.mono' (hTm M).aestronglyMeasurable (ae_of_all _ fun x => hTle M x)
  have hTlim : Tendsto (fun M : ℕ => ∫ x, T M x ∂P) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ)) E
      (fun M => (hTm M).aestronglyMeasurable) hEi (fun M => ae_of_all _ fun x => hTle M x)
      (ae_of_all _ fun x => ?_)
    · simpa using this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈E x⌉₊] with M hM
      have : E x ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast hM)
      show (0 : ℝ) = max (E x - ((M : ℝ) + 1)) 0
      exact (max_eq_right (by linarith)).symm
  have hSL := fun M : ℕ => slln_coord P (T M) (hTm M) (hTi M)
  filter_upwards [ae_all_iff.2 hSL,
    ae_all_iff.2 fun M : ℕ => hGC ((M : ℝ) + 1) (by positivity)] with ω hA hD
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := ((tendsto_order.1 hTlim).2 (ε / 4) (by positivity)).exists
  have h1 := (tendsto_order.1 (hA M)).2 (∫ x, T M x ∂P + ε / 4) (by linarith)
  have h2 := (tendsto_order.1 (hD M)).2 (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (h2.and (eventually_ge_atTop 1)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hs, hd, hn1⟩ := hN n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set M' : ℝ := (M : ℝ) + 1 with hM'
  have hM'0 : 0 ≤ M' := by positivity
  set D : ℝ := ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i : Fin n, max (-M') (min M' (G j (ω i))) -
    ∫ x, max (-M') (min M' (G j x)) ∂P| with hDdef
  have hclipT : ∀ j x, |G j x - max (-M') (min M' (G j x))| ≤ T M x := fun j x =>
    (clip_sub_le _ _).trans (max_le_max (sub_le_sub_right (hGE j x) _) le_rfl)
  have hc1 : ∀ u : ℝ, |max (-M') (min M' u)| ≤ M' := fun u => by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclipm : ∀ j, Measurable fun x => max (-M') (min M' (G j x)) := fun j =>
    measurable_const.max (measurable_const.min (hGm j))
  have hclipi : ∀ j, Integrable (fun x => max (-M') (min M' (G j x))) P := fun j =>
    Integrable.of_bound (hclipm j).aestronglyMeasurable M' (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hc1 _)
  have hbdd : BddAbove (Set.range fun j : ι => |(1 / (n : ℝ)) * ∑ i : Fin n,
      max (-M') (min M' (G j (ω i))) - ∫ x, max (-M') (min M' (G j x)) ∂P|) := by
    refine ⟨M' + M', ?_⟩
    rintro _ ⟨j, rfl⟩
    have ha : |(1 / (n : ℝ)) * ∑ i : Fin n, max (-M') (min M' (G j (ω i)))| ≤ M' := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
      calc 1 / (n : ℝ) * |∑ i : Fin n, max (-M') (min M' (G j (ω i)))|
          ≤ 1 / (n : ℝ) * ∑ _i : Fin n, M' :=
            mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
              (sum_le_sum fun i _ => hc1 _)) (by positivity)
        _ = M' := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    have hb : |∫ x, max (-M') (min M' (G j x)) ∂P| ≤ M' := by
      have := norm_integral_le_of_norm_le_const (μ := P) (C := M')
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hc1 (G j x))
      rw [Real.norm_eq_abs, probReal_univ, mul_one] at this; exact this
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have hpt : ∀ j, |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P| ≤
      |(1 / (n : ℝ)) * ∑ i : Fin n, max (-M') (min M' (G j (ω i))) -
        ∫ x, max (-M') (min M' (G j x)) ∂P| +
      (1 / (n : ℝ)) * ∑ i : Fin n, T M (ω i) + ∫ x, T M x ∂P := by
    intro j
    have e1 : (1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P =
        (1 / (n : ℝ)) * ∑ i : Fin n, G j (ω i) := by
      simp only [G, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      field_simp
    have e2 : |(1 / (n : ℝ)) * ∑ i : Fin n, G j (ω i) -
        (1 / (n : ℝ)) * ∑ i : Fin n, max (-M') (min M' (G j (ω i)))| ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, T M (ω i) := by
      rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
      exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun i _ => hclipT j _)) (by positivity)
    have e3 : |∫ x, max (-M') (min M' (G j x)) ∂P| ≤ ∫ x, T M x ∂P := by
      have : ∫ x, max (-M') (min M' (G j x)) ∂P =
          ∫ x, (max (-M') (min M' (G j x)) - G j x) ∂P := by
        rw [integral_sub (hclipi j) (hGi j), hG0 j, sub_zero]
      rw [this]
      refine abs_integral_le_integral_abs.trans
        (integral_mono ((hclipi j).sub (hGi j)).abs (hTi M) fun x => ?_)
      rw [abs_sub_comm]; exact hclipT j x
    rw [e1]
    calc |(1 / (n : ℝ)) * ∑ i : Fin n, G j (ω i)|
        = |((1 / (n : ℝ)) * ∑ i : Fin n, G j (ω i) -
            (1 / (n : ℝ)) * ∑ i : Fin n, max (-M') (min M' (G j (ω i)))) +
          ((1 / (n : ℝ)) * ∑ i : Fin n, max (-M') (min M' (G j (ω i))) -
            ∫ x, max (-M') (min M' (G j x)) ∂P) +
          ∫ x, max (-M') (min M' (G j x)) ∂P| := by congr 1; ring
      _ ≤ _ := abs_add_three _ _ _
      _ ≤ _ := by linarith
  have hsup : ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P| ≤
      D + (1 / (n : ℝ)) * ∑ i : Fin n, T M (ω i) + ∫ x, T M x ∂P :=
    ciSup_le fun j => (hpt j).trans (add_le_add (add_le_add (le_ciSup hbdd j) le_rfl) le_rfl)
  have hnn : 0 ≤ ⨆ j : ι, |(1 / (n : ℝ)) * ∑ i : Fin n, F j (ω i) - ∫ x, F j x ∂P| :=
    Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith
