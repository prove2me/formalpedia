-- Prove2me | solution 1 for SecondBestMatch.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:23:52.810721+00:00
-- url     : https://prove2.me/submissions/f9685367-fea6-4120-8dad-f8b82098bdae

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_34.hex_48.Def_SecondBestMatch_firstBestGFT
import Definitions.hex_7c.hex_e7.Def_SecondBestMatch_maxTrades
import Definitions.hex_9a.hex_84.Def_SecondBestMatch_roundedMarket

open MeasureTheory Set Filter Topology MatchingGFT.TightE

namespace SecondBestMatch.C1Aux

section Lib
variable {B S : Type*} [Fintype B] [Fintype S] (m : Market B S)

theorem sellerMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (sellerMeasure m) := by
  haveI := fun j => (hm.sellerLaw_valid j).1
  unfold sellerMeasure; infer_instance

theorem buyerMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (buyerMeasure m) := by
  haveI := fun i => (hm.buyerLaw_valid i).1
  unfold buyerMeasure; infer_instance

theorem typeMeasure_isProb (hm : m.IsValid) : IsProbabilityMeasure (typeMeasure m) := by
  haveI := sellerMeasure_isProb m hm
  haveI := buyerMeasure_isProb m hm
  unfold typeMeasure; infer_instance

theorem mp_buyer (hm : m.IsValid) (i : B) :
    MeasurePreserving (fun t : Profile B S => t.1 i) (typeMeasure m) (m.buyerLaw i) := by
  haveI := sellerMeasure_isProb m hm
  haveI := fun i => (hm.buyerLaw_valid i).1
  have h1 : MeasurePreserving Prod.fst ((buyerMeasure m).prod (sellerMeasure m)) (buyerMeasure m) :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Function.eval i) (buyerMeasure m) (m.buyerLaw i) :=
    measurePreserving_eval _ i
  exact h2.comp h1

theorem mp_seller (hm : m.IsValid) (j : S) :
    MeasurePreserving (fun t : Profile B S => t.2 j) (typeMeasure m) (m.sellerLaw j) := by
  haveI := buyerMeasure_isProb m hm
  haveI := sellerMeasure_isProb m hm
  haveI := fun j => (hm.sellerLaw_valid j).1
  have h1 : MeasurePreserving Prod.snd ((buyerMeasure m).prod (sellerMeasure m)) (sellerMeasure m) :=
    measurePreserving_snd
  have h2 : MeasurePreserving (Function.eval j) (sellerMeasure m) (m.sellerLaw j) :=
    measurePreserving_eval _ j
  exact h2.comp h1
end Lib

noncomputable def rb (n : ℕ) (v : ℝ) : ℝ := (2 : ℝ) ^ (-(n : ℤ)) * (⌊v / (2 : ℝ) ^ (-(n : ℤ))⌋ : ℝ)
noncomputable def rs (n : ℕ) (c : ℝ) : ℝ :=
  min 1 ((2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ))

theorem measurable_rb (n : ℕ) : Measurable (rb n) := by
  unfold rb; fun_prop

theorem measurable_rs (n : ℕ) : Measurable (rs n) := by
  unfold rs; fun_prop

theorem rb_le (n : ℕ) (v : ℝ) : rb n v ≤ v ∧ v - rb n v ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  unfold rb
  have h1 := Int.floor_le (v / (2 : ℝ) ^ (-(n : ℤ)))
  have h2 := Int.lt_floor_add_one (v / (2 : ℝ) ^ (-(n : ℤ)))
  have e : (2 : ℝ) ^ (-(n : ℤ)) * (v / (2 : ℝ) ^ (-(n : ℤ))) = v := by field_simp
  constructor
  · calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * (v / (2 : ℝ) ^ (-(n : ℤ))) := by gcongr
      _ = v := e
  · have := mul_lt_mul_of_pos_left h2 hd
    rw [mul_add, e] at this; linarith

theorem rs_ge (n : ℕ) (c : ℝ) (hc : c ≤ 1) : c ≤ rs n c ∧ rs n c - c ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  unfold rs
  have h1 := Int.le_ceil (c / (2 : ℝ) ^ (-(n : ℤ)))
  have h2 := Int.ceil_lt_add_one (c / (2 : ℝ) ^ (-(n : ℤ)))
  have e : (2 : ℝ) ^ (-(n : ℤ)) * (c / (2 : ℝ) ^ (-(n : ℤ))) = c := by field_simp
  have k1 : c ≤ (2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ) := by
    calc c = _ := e.symm
      _ ≤ _ := by gcongr
  have k2 : (2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ) < c + (2 : ℝ) ^ (-(n : ℤ)) := by
    have := mul_lt_mul_of_pos_left h2 hd
    rw [mul_add, e] at this; linarith
  refine ⟨le_min hc k1, ?_⟩
  have := min_le_right (1 : ℝ) ((2 : ℝ) ^ (-(n : ℤ)) * (⌈c / (2 : ℝ) ^ (-(n : ℤ))⌉ : ℝ))
  linarith

theorem rb_mem (n : ℕ) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) : rb n v ∈ Icc (0 : ℝ) 1 := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  refine ⟨?_, (rb_le n v).1.trans hv.2⟩
  unfold rb
  have : (0 : ℝ) ≤ (⌊v / (2 : ℝ) ^ (-(n : ℤ))⌋ : ℝ) := by
    exact_mod_cast Int.floor_nonneg.2 (div_nonneg hv.1 hd.le)
  positivity

theorem rs_mem (n : ℕ) (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) : rs n c ∈ Icc (0 : ℝ) 1 :=
  ⟨hc.1.trans (rs_ge n c hc.2).1, by unfold rs; exact min_le_left _ _⟩

variable {B S : Type*} [Fintype B] [Fintype S]
set_option linter.unusedSectionVars false

noncomputable def R (n : ℕ) (t : Profile B S) : Profile B S :=
  (fun i => rb n (t.1 i), fun j => rs n (t.2 j))

theorem measurable_R (n : ℕ) : Measurable (R (B := B) (S := S) n) := by
  unfold R
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun i => (measurable_rb n).comp ((measurable_pi_apply i).comp measurable_fst)
  · exact measurable_pi_lambda _ fun j => (measurable_rs n).comp ((measurable_pi_apply j).comp measurable_snd)

theorem typeMeasure_rounded (m : Market B S) (hm : m.IsValid) (n : ℕ) :
    typeMeasure (roundedMarket m n) = (typeMeasure m).map (R n) := by
  haveI := fun i => (hm.buyerLaw_valid i).1
  haveI := fun j => (hm.sellerLaw_valid j).1
  classical
  haveI := sellerMeasure_isProb m hm
  haveI := buyerMeasure_isProb m hm
  have hb : buyerMeasure (roundedMarket m n) = (buyerMeasure m).map (fun x i => rb n (x i)) := by
    unfold buyerMeasure
    rw [Measure.pi_map_pi (fun i => (measurable_rb n).aemeasurable)]
    rfl
  have hs : sellerMeasure (roundedMarket m n) = (sellerMeasure m).map (fun x j => rs n (x j)) := by
    unfold sellerMeasure
    rw [Measure.pi_map_pi (fun j => (measurable_rs n).aemeasurable)]
    rfl
  unfold typeMeasure
  rw [hb, hs, Measure.map_prod_map]
  · rfl
  · exact measurable_pi_lambda _ fun i => (measurable_rb n).comp (measurable_pi_apply i)
  · exact measurable_pi_lambda _ fun j => (measurable_rs n).comp (measurable_pi_apply j)

noncomputable def g (m : Market B S) (t : Profile B S) : ℝ := ⨆ M : m.family, gft (M : Finset (B × S)) t

theorem measurable_gft (M : Finset (B × S)) : Measurable fun t : Profile B S => gft M t := by
  unfold gft
  refine Finset.measurable_sum _ fun e _ => ?_
  exact ((measurable_pi_apply e.1).comp measurable_fst).sub ((measurable_pi_apply e.2).comp measurable_snd)

theorem measurable_g (m : Market B S) : Measurable (g m) := by
  unfold g
  exact Measurable.iSup fun M => measurable_gft _

theorem bdd (m : Market B S) (t : Profile B S) :
    BddAbove (Set.range fun M : m.family => gft (M : Finset (B × S)) t) := (Set.finite_range _).bddAbove

theorem gft_le (M : Finset (B × S)) (t t' : Profile B S) (h : ∀ e ∈ M, t'.1 e.1 - t'.2 e.2 ≤ t.1 e.1 - t.2 e.2) :
    gft M t' ≤ gft M t := Finset.sum_le_sum h

theorem card_le (m : Market B S) (M : Finset (B × S)) (hM : M ∈ m.family) : M.card ≤ maxTrades m :=
  Finset.le_sup (f := Finset.card) hM

/-- In the unit cube, `|g t| ≤ maxTrades`. -/
theorem g_bound (m : Market B S) (hm : m.IsValid) (t : Profile B S)
    (ht : (∀ i, t.1 i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, t.2 j ∈ Icc (0 : ℝ) 1) : |g m t| ≤ maxTrades m := by
  haveI : Nonempty m.family := by
    obtain ⟨M, hM⟩ := hm.family_nonempty; exact ⟨⟨M, hM⟩⟩
  obtain ⟨M, hM⟩ := exists_eq_ciSup_of_finite (f := fun M : m.family => gft (M : Finset (B × S)) t)
  unfold g; rw [← hM]
  have hc := card_le m M.1 M.2
  have : |gft (M : Finset (B × S)) t| ≤ ((M : Finset (B × S)).card : ℝ) := by
    unfold gft
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ e ∈ (M : Finset (B × S)), |t.1 e.1 - t.2 e.2| ≤ 1 := by
      intro e _
      have h1 := ht.1 e.1; have h2 := ht.2 e.2
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    calc _ ≤ ∑ e ∈ (M : Finset (B × S)), (1 : ℝ) := Finset.sum_le_sum this
      _ = _ := by simp
  exact this.trans (by exact_mod_cast hc)

theorem ae_cube (m : Market B S) (hm : m.IsValid) (hu : (∀ i, IsSupportedOnUnit (m.buyerLaw i)) ∧
    ∀ j, IsSupportedOnUnit (m.sellerLaw j)) :
    ∀ᵐ t ∂typeMeasure m, (∀ i, t.1 i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, t.2 j ∈ Icc (0 : ℝ) 1 := by
  classical
  have hb : ∀ i, ∀ᵐ t ∂(typeMeasure m), t.1 i ∈ Icc (0 : ℝ) 1 := by
    intro i
    haveI := (hm.buyerLaw_valid i).1
    have : ∀ᵐ x ∂(m.buyerLaw i), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hu.1 i)
    exact (mp_buyer m hm i).quasiMeasurePreserving.ae this
  have hs : ∀ j, ∀ᵐ t ∂(typeMeasure m), t.2 j ∈ Icc (0 : ℝ) 1 := by
    intro j
    haveI := (hm.sellerLaw_valid j).1
    have : ∀ᵐ x ∂(m.sellerLaw j), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hu.2 j)
    exact (mp_seller m hm j).quasiMeasurePreserving.ae this
  filter_upwards [ae_all_iff.2 hb, ae_all_iff.2 hs] with t h1 h2 using ⟨h1, h2⟩

end SecondBestMatch.C1Aux

namespace SecondBestMatch.C1Aux

variable {B S : Type*} [Fintype B] [Fintype S]
set_option linter.unusedSectionVars false

theorem R_cube (n : ℕ) (t : Profile B S)
    (ht : (∀ i, t.1 i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, t.2 j ∈ Icc (0 : ℝ) 1) :
    (∀ i, (R n t).1 i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, (R n t).2 j ∈ Icc (0 : ℝ) 1 :=
  ⟨fun i => rb_mem n _ (ht.1 i), fun j => rs_mem n _ (ht.2 j)⟩

theorem g_upper (m : Market B S) (hm : m.IsValid) (n : ℕ) (t : Profile B S)
    (ht : (∀ i, t.1 i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, t.2 j ∈ Icc (0 : ℝ) 1) :
    g m (R n t) ≤ g m t := by
  haveI : Nonempty m.family := by
    obtain ⟨M, hM⟩ := hm.family_nonempty; exact ⟨⟨M, hM⟩⟩
  unfold g
  refine ciSup_mono (bdd m t) fun M => gft_le _ _ _ fun e _ => ?_
  have h1 := (rb_le n (t.1 e.1)).1
  have h2 := (rs_ge n (t.2 e.2) (ht.2 e.2).2).1
  show rb n (t.1 e.1) - rs n (t.2 e.2) ≤ t.1 e.1 - t.2 e.2
  linarith

theorem g_lower (m : Market B S) (hm : m.IsValid) (n : ℕ) (t : Profile B S)
    (ht : (∀ i, t.1 i ∈ Icc (0 : ℝ) 1) ∧ ∀ j, t.2 j ∈ Icc (0 : ℝ) 1) :
    g m t - 2 * (maxTrades m : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ g m (R n t) := by
  haveI : Nonempty m.family := by
    obtain ⟨M, hM⟩ := hm.family_nonempty; exact ⟨⟨M, hM⟩⟩
  obtain ⟨M, hM⟩ := exists_eq_ciSup_of_finite (f := fun M : m.family => gft (M : Finset (B × S)) t)
  have hd : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have hle : gft (M : Finset (B × S)) (R n t) ≤ g m (R n t) := by
    unfold g; exact le_ciSup (bdd m (R n t)) M
  have hloss : gft (M : Finset (B × S)) t - ((M : Finset (B × S)).card : ℝ) * (2 * (2 : ℝ) ^ (-(n : ℤ))) ≤
      gft (M : Finset (B × S)) (R n t) := by
    unfold gft
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    have h1 := (rb_le n (t.1 e.1)).2
    have h2 := (rs_ge n (t.2 e.2) (ht.2 e.2).2).2
    show t.1 e.1 - t.2 e.2 - 2 * (2 : ℝ) ^ (-(n : ℤ)) ≤ rb n (t.1 e.1) - rs n (t.2 e.2)
    linarith
  have hc : ((M : Finset (B × S)).card : ℝ) ≤ maxTrades m := by exact_mod_cast card_le m M.1 M.2
  have : g m t = gft (M : Finset (B × S)) t := by unfold g; exact hM.symm
  rw [this]
  nlinarith

theorem integrable_g (m : Market B S) (hm : IsUnitMarket m) :
    Integrable (g m) (typeMeasure m) := by
  classical
  haveI := typeMeasure_isProb m hm.1
  refine Integrable.of_bound (measurable_g m).aestronglyMeasurable (maxTrades m) ?_
  filter_upwards [ae_cube m hm.1 hm.2] with t ht
  exact g_bound m hm.1 t ht

theorem integrable_gR (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) :
    Integrable (fun t => g m (R n t)) (typeMeasure m) := by
  classical
  haveI := typeMeasure_isProb m hm.1
  refine Integrable.of_bound ((measurable_g m).comp (measurable_R n)).aestronglyMeasurable
    (maxTrades m) ?_
  filter_upwards [ae_cube m hm.1 hm.2] with t ht
  exact g_bound m hm.1 _ (R_cube n t ht)

theorem fb_rounded (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) :
    firstBestGFT (roundedMarket m n) = ∫ t, g m (R n t) ∂typeMeasure m := by
  rw [firstBestGFT, typeMeasure_rounded m hm.1 n]
  exact integral_map (measurable_R n).aemeasurable (measurable_g m).aestronglyMeasurable

theorem bounds (m : Market B S) (hm : IsUnitMarket m) (n : ℕ) :
    firstBestGFT m - 2 * (maxTrades m : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
        firstBestGFT (roundedMarket m n) ∧
      firstBestGFT (roundedMarket m n) ≤ firstBestGFT m := by
  classical
  haveI := typeMeasure_isProb m hm.1
  have hfb : firstBestGFT m = ∫ t, g m t ∂typeMeasure m := rfl
  rw [fb_rounded m hm n, hfb]
  constructor
  · have : ∫ t, g m t ∂typeMeasure m - 2 * (maxTrades m : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
        ∫ t, (g m t - 2 * (maxTrades m : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) ∂typeMeasure m := by
      rw [integral_sub (integrable_g m hm) (integrable_const _)]; simp
    rw [this]
    refine integral_mono_ae ((integrable_g m hm).sub (integrable_const _)) (integrable_gR m hm n) ?_
    filter_upwards [ae_cube m hm.1 hm.2] with t ht
    exact g_lower m hm.1 n t ht
  · refine integral_mono_ae (integrable_gR m hm n) (integrable_g m hm) ?_
    filter_upwards [ae_cube m hm.1 hm.2] with t ht
    exact g_upper m hm.1 n t ht

end SecondBestMatch.C1Aux

open SecondBestMatch SecondBestMatch.C1Aux in
theorem solution {B S : Type*} [Fintype B] [Fintype S] (m : Market B S) (hm : IsUnitMarket m) :
    (∀ n : ℕ, 1 ≤ n →
      firstBestGFT m - 2 * (maxTrades m : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
          firstBestGFT (roundedMarket m n) ∧
        firstBestGFT (roundedMarket m n) ≤ firstBestGFT m) ∧
    Tendsto (fun n : ℕ => firstBestGFT (roundedMarket m n)) atTop (𝓝 (firstBestGFT m)) := by
  refine ⟨fun n _ => bounds m hm n, ?_⟩
  have h0 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    have : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) = fun n : ℕ => ((1 : ℝ) / 2) ^ n := by
      funext n; rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [this]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun n : ℕ => firstBestGFT m - 2 * (maxTrades m : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))
      atTop (𝓝 (firstBestGFT m)) := by
    have := (h0.const_mul (2 * (maxTrades m : ℝ))).const_sub (firstBestGFT m)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (bounds m hm n).1) (fun n => (bounds m hm n).2)
