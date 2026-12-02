-- Prove2me | solution 1 for NegativeDP.OptEq.theorem52d
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:16:42.388626+00:00
-- url     : https://prove2.me/submissions/49874d41-e740-4c35-8711-142fea491947

import Definitions.hex_40.hex_76.Def_NegativeDP_OptEq_Model
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open DiscountedDP.Stationary (Hist Plan MarkovPlan)
open NegativeDP.Stationary

lemma r9ndp_T_mono {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : NegativeDP.Stationary.Problem S A) (f : {g : S → A // Measurable g})
    (u v : S → EReal) (huv : u ≤ v) : T P f u ≤ T P f v := by
  intro s
  unfold T
  rw [EReal.neg_le_neg_iff]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (lintegral_mono fun t =>
    add_le_add le_rfl (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (huv t))))

lemma r9ndp_T_cont {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (P : NegativeDP.Stationary.Problem S A) (f : {g : S → A // Measurable g})
    (uj : ℕ → S → EReal) (u : S → EReal) (huj : ∀ j, IsNegM (uj j)) (hu : IsNegM u) :
    ((Antitone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
      ∀ s, Antitone (fun j => T P f (uj j) s) ∧
        Tendsto (fun j => T P f (uj j) s) atTop (𝓝 (T P f u s))) ∧
    ((Monotone uj ∧ ∀ s, Tendsto (fun j => uj j s) atTop (𝓝 (u s))) →
      ∀ s, ⊥ < (⨆ j, T P f (uj j) s) →
        Monotone (fun j => T P f (uj j) s) ∧
          Tendsto (fun j => T P f (uj j) s) atTop (𝓝 (T P f u s))) := by
  let L : ℕ → S → S → ℝ≥0∞ := fun j s t =>
    ENNReal.ofReal (-P.r (s, f.1 s, t)) + (-(uj j t)).toENNReal
  let F : S → S → ℝ≥0∞ := fun s t =>
    ENNReal.ofReal (-P.r (s, f.1 s, t)) + (-(u t)).toENNReal
  have hLm : ∀ j s, Measurable (L j s) := by
    intro j s
    exact (ENNReal.measurable_ofReal.comp (P.r_measurable.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).neg).add
      (EReal.continuous_toENNReal.measurable.comp (huj j).1.neg)
  have hLim : (∀ t, Tendsto (fun j => uj j t) atTop (𝓝 (u t))) →
      ∀ s t, Tendsto (fun j => L j s t) atTop (𝓝 (F s t)) := by
    intro hlim s t
    exact tendsto_const_nhds.add (EReal.continuous_toENNReal.continuousAt.tendsto.comp
      (continuous_neg.continuousAt.tendsto.comp (hlim t)))
  have hLift : ∀ s, Tendsto (fun j => ∫⁻ t, L j s t ∂P.q (s, f.1 s)) atTop
      (𝓝 (∫⁻ t, F s t ∂P.q (s, f.1 s))) →
      Tendsto (fun j => T P f (uj j) s) atTop (𝓝 (T P f u s)) := by
    intro s hh
    exact continuous_neg.continuousAt.tendsto.comp
      (continuous_coe_ennreal_ereal.continuousAt.tendsto.comp hh)
  constructor
  · rintro ⟨ha, ht⟩ s
    refine ⟨fun i j hij => r9ndp_T_mono P f _ _ (ha hij) s, hLift s ?_⟩
    apply lintegral_tendsto_of_tendsto_of_monotone (fun j => (hLm j s).aemeasurable)
    · exact Filter.Eventually.of_forall fun t i j hij =>
        add_le_add le_rfl (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (ha hij t)))
    · exact Filter.Eventually.of_forall (hLim ht s)
  · rintro ⟨hm, ht⟩ s hs
    refine ⟨fun i j hij => r9ndp_T_mono P f _ _ (hm hij) s, hLift s ?_⟩
    obtain ⟨k, hk⟩ := (lt_iSup_iff).1 hs
    have hfinite : (∫⁻ t, L k s t ∂P.q (s, f.1 s)) ≠ ⊤ := by
      intro hbad
      have hb : T P f (uj k) s = ⊥ := by
        change -((∫⁻ t, L k s t ∂P.q (s, f.1 s) : ℝ≥0∞) : EReal) = ⊥
        rw [hbad]
        simp
      rw [hb] at hk
      exact lt_irrefl _ hk
    apply (tendsto_add_atTop_iff_nat k).1
    apply lintegral_tendsto_of_tendsto_of_antitone
      (fun j => (hLm (j + k) s).aemeasurable)
    · exact Filter.Eventually.of_forall fun t i j hij =>
        add_le_add le_rfl (EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hm (Nat.add_le_add_right hij k) t)))
    · simpa only [zero_add] using hfinite
    · exact Filter.Eventually.of_forall fun t => (hLim ht s t).comp (tendsto_add_atTop_nat k)

open NegativeDP.OptEq

theorem solution {S A : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] (P : NegativeDP.Stationary.Problem S A) (π : MarkovPlan S A) (uj : ℕ → S → EReal) (u : S → EReal)
    (huj : ∀ j, NegativeDP.Stationary.IsNegM (uj j)) :
    (Antitone uj → (∀ s, u s = ⨅ j, uj j s) →
        ∀ s, U P π u s ≤ ⨅ j, U P π (uj j) s) ∧
    (Monotone uj → (∀ s, u s = ⨆ j, uj j s) →
        (∀ s, ⨆ j, U P π (uj j) s ≤ U P π u s) ∧
        ∀ s, (∀ n, ⊥ < ⨆ j, NegativeDP.Stationary.T P (π n) (uj j) s) → ⨆ j, U P π (uj j) s = U P π u s) := by
  have hm : ∀ (a b : S → EReal), a ≤ b → ∀ s, U P π a s ≤ U P π b s := by
    intro a b hab s
    exact iSup_mono fun n => r9ndp_T_mono P (π n) a b hab s
  constructor
  · intro ha he s
    apply le_iInf
    intro j
    apply hm u (uj j)
    intro t
    rw [he t]
    exact iInf_le _ j
  · intro ha he
    have hfun : u = fun s => ⨆ j, uj j s := funext he
    have hu : NegativeDP.Stationary.IsNegM u := by
      rw [hfun]
      exact ⟨Measurable.iSup fun j => (huj j).1, fun t => iSup_le fun j => (huj j).2 t⟩
    have hlim : ∀ t, Tendsto (fun j => uj j t) atTop (𝓝 (u t)) := by
      intro t
      rw [he t]
      exact tendsto_atTop_iSup (fun i j hij => ha hij t)
    constructor
    · intro s
      apply iSup_le
      intro j
      apply hm (uj j) u
      intro t
      rw [he t]
      exact le_iSup (fun k => uj k t) j
    · intro s hs
      have ht : ∀ n, T P (π n) u s = ⨆ j, T P (π n) (uj j) s := by
        intro n
        have hc := (r9ndp_T_cont P (π n) uj u huj hu).2 ⟨ha, hlim⟩ s (hs n)
        exact tendsto_nhds_unique hc.2 (tendsto_atTop_iSup hc.1)
      change (⨆ j, ⨆ n, T P (π n) (uj j) s) = ⨆ n, T P (π n) u s
      simp_rw [ht]
      rw [iSup_comm]
