-- Prove2me | solution 1 for ProcurementPoA.DeterministicCap.capped_to_value_auction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:36:57.921855+00:00
-- url     : https://prove2.me/submissions/39b88cfd-23e1-45a7-a6f0-caf6e5d15f16

import Mathlib
import Definitions.hex_39.hex_16.Def_ProcurementPoA_DeterministicCap_ValueAuction

open MeasureTheory ProbabilityTheory

namespace CVAux
open ProcurementPoA.DeterministicCap

noncomputable def sigma' {n : ℕ} (T : ℝ) (σ : MixedProfile n) : MixedProfile n where
  bid i := (σ.bid i).map (fun b => T - b)
  markov i := Kernel.IsMarkovKernel.map _ (by fun_prop)

noncomputable def tau' {n : ℕ} (T : ℝ) (τ : TieRule n) : ValueAuction.TieRule n where
  select := τ.select.comap (fun y j => T - y j) (by fun_prop)
  markov := by infer_instance
  highest_only := by
    intro y
    rw [Kernel.comap_apply]
    filter_upwards [τ.lowest_only (fun j => T - y j)] with i hi j
    have := hi j
    linarith

lemma hemb (T : ℝ) : MeasurableEmbedding (fun b : ℝ => T - b) :=
  (MeasurableEquiv.subLeft T).measurableEmbedding

lemma sigma'_apply {n : ℕ} (T : ℝ) (σ : MixedProfile n) (i : Suppliers n) (c : ℝ) :
    (sigma' T σ).bid i c = (σ.bid i c).map (fun b => T - b) := by
  simp only [sigma']
  rw [Kernel.map_apply _ (by fun_prop)]

lemma marginal_eq {n : ℕ} (T : ℝ) (D : IndependentTypes n) (σ : MixedProfile n) (i : Suppliers n) :
    marginalBidLaw D (sigma' T σ) i = (marginalBidLaw D σ i).map (fun b => T - b) := by
  unfold marginalBidLaw
  rw [Measure.map_comp _ _ (by fun_prop)]
  rfl

lemma pi_marginal_eq {n : ℕ} (T : ℝ) (D : IndependentTypes n) (σ : MixedProfile n) :
    Measure.pi (marginalBidLaw D (sigma' T σ)) =
      (Measure.pi (marginalBidLaw D σ)).map (fun x j => T - x j) := by
  have : marginalBidLaw D (sigma' T σ) = fun i => (marginalBidLaw D σ i).map (fun b => T - b) :=
    funext (marginal_eq T D σ)
  rw [this]
  have hμ : ∀ i, SigmaFinite ((marginalBidLaw D σ i).map (fun b => T - b)) := fun i => by
    have : IsProbabilityMeasure ((marginalBidLaw D σ i).map (fun b => T - b)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    infer_instance
  rw [Measure.pi_map_pi (f := fun _ b => T - b) (fun i => by fun_prop)]

lemma interimWin_eq {n : ℕ} (T : ℝ) (D : IndependentTypes n) (τ : TieRule n) (σ : MixedProfile n)
    (i : Suppliers n) (a : ℝ) :
    ValueAuction.interimWin D (tau' T τ) (sigma' T σ) i a =
      if 0 ≤ a then interimWin D τ σ i (T - a) else 0 := by
  unfold ValueAuction.interimWin
  split_ifs with ha
  · rw [pi_marginal_eq]
    let e : (Suppliers n → ℝ) ≃ᵐ (Suppliers n → ℝ) :=
      MeasurableEquiv.piCongrRight (fun _ => MeasurableEquiv.subLeft T)
    have he : (fun x : Suppliers n → ℝ => fun j => T - x j) = ⇑e := rfl
    rw [he, lintegral_map_equiv]
    unfold interimWin
    congr 1
    funext bs
    simp only [tau', Kernel.comap_apply]
    congr 2
    funext j
    by_cases hj : j = i
    · subst hj; simp [Function.update]
    · simp only [Function.update, hj, dif_neg, not_false_eq_true]
      show T - (T - bs j) = bs j
      ring
  · rfl

lemma highest_eq {n : ℕ} (T : ℝ) (c : Suppliers n → ℝ) :
    ValueAuction.highest (fun i => max (T - c i) 0) = max (T - lowest c) 0 := by
  unfold ValueAuction.highest lowest
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    have : Finset.univ.inf' Finset.univ_nonempty c ≤ c i := Finset.inf'_le _ (Finset.mem_univ i)
    exact max_le_max (by linarith) le_rfl
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Suppliers n)) c
    rw [hj]
    exact Finset.le_sup' (fun i => max (T - c i) 0) (Finset.mem_univ j)

lemma ofReal_max0 (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

lemma utility_eq_of_le {n : ℕ} (T : ℝ) (D : IndependentTypes n) (τ : TieRule n) (σ : MixedProfile n)
    (i : Suppliers n) (c a : ℝ) (hc : c ≤ T) :
    ValueAuction.utility D (tau' T τ) (sigma' T σ) (fun _ c => max (T - c) 0) i c a =
      interimUtility D τ σ T i c (T - a) := by
  unfold ValueAuction.utility interimUtility
  dsimp only
  rw [interimWin_eq, max_eq_left (by linarith)]
  by_cases ha : 0 ≤ a
  · rw [if_pos ha, if_pos (by linarith)]; ring_nf
  · rw [if_neg ha, if_neg (by linarith)]; simp

lemma playLaw_eq {n : ℕ} (T : ℝ) (D : IndependentTypes n) (σ : MixedProfile n) :
    playLaw D (sigma' T σ) =
      (playLaw D σ).map (fun x j => ((x j).1, T - (x j).2)) := by
  unfold playLaw
  have h1 : ∀ i, D.law i ⊗ₘ (sigma' T σ).bid i =
      (D.law i ⊗ₘ σ.bid i).map (Prod.map id (fun b => T - b)) := fun i => by
    simp only [sigma']
    rw [Measure.compProd_map (by fun_prop)]
  simp_rw [h1]
  have hμ : ∀ i, SigmaFinite ((D.law i ⊗ₘ σ.bid i).map (Prod.map id (fun b => T - b))) := fun i => by
    have : IsProbabilityMeasure ((D.law i ⊗ₘ σ.bid i).map (Prod.map id (fun b => T - b))) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    infer_instance
  rw [← Measure.pi_map_pi (f := fun _ => Prod.map id (fun b => T - b)) (fun i => by fun_prop)]
  rfl

end CVAux

open CVAux in
theorem solution
    (R T : ℝ) (hR : 1 ≤ R) (hT : 1 ≤ T)
    {n : ℕ} (D : ProcurementPoA.DeterministicCap.IndependentTypes n)
    (τ : ProcurementPoA.DeterministicCap.TieRule n)
    (σ : ProcurementPoA.DeterministicCap.MixedProfile n)
    (hcost : ProcurementPoA.DeterministicCap.InCostInterval D 1 R)
    (heq : ProcurementPoA.DeterministicCap.IsBNE D τ σ T) :
    ∃ (τ' : ProcurementPoA.DeterministicCap.ValueAuction.TieRule n)
      (σ' : ProcurementPoA.DeterministicCap.MixedProfile n),
      ProcurementPoA.DeterministicCap.ValueAuction.IsBNE D τ' σ'
        (fun _ c => max (T - c) 0) ∧
      (∫⁻ c, ENNReal.ofReal
          (ProcurementPoA.DeterministicCap.ValueAuction.highest
            (fun i => max (T - c i) 0))
          ∂(ProcurementPoA.DeterministicCap.typeLaw D)) =
        ∫⁻ c, ENNReal.ofReal (T - ProcurementPoA.DeterministicCap.lowest c)
          ∂(ProcurementPoA.DeterministicCap.typeLaw D) ∧
      (∫⁻ x, ProcurementPoA.DeterministicCap.ValueAuction.welfare τ'
          (fun _ c => max (T - c) 0) x
          ∂(ProcurementPoA.DeterministicCap.playLaw D σ')) =
        ∫⁻ x, (if ProcurementPoA.DeterministicCap.lowest (fun i => (x i).2) ≤ T then
            ∑ i, ENNReal.ofReal (T - (x i).1) * τ.select (fun j => (x j).2) {i} else 0)
          ∂(ProcurementPoA.DeterministicCap.playLaw D σ) := by
  refine ⟨tau' T τ, sigma' T σ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i c hc
    rw [sigma'_apply, (hemb T).ae_map_iff]
    filter_upwards [heq.1 i c hc] with b hb
    exact le_trans (by linarith) (le_max_left _ _)
  · intro i c hc
    rw [sigma'_apply, (hemb T).ae_map_iff]
    filter_upwards [heq.1 i c hc, heq.2 i c hc] with b hb hbr
    intro a
    by_cases hcT : c ≤ T
    · rw [utility_eq_of_le T D τ σ i c a hcT, utility_eq_of_le T D τ σ i c (T - b) hcT,
        sub_sub_cancel]
      exact hbr (T - a)
    · push Not at hcT
      unfold ProcurementPoA.DeterministicCap.ValueAuction.utility
      dsimp only
      rw [interimWin_eq, interimWin_eq, max_eq_right (by linarith),
        if_neg (show ¬ (0 ≤ T - b) by linarith)]
      simp only [ENNReal.toReal_zero, mul_zero]
      split_ifs with ha
      · nlinarith [ENNReal.toReal_nonneg (a := ProcurementPoA.DeterministicCap.interimWin D τ σ i (T - a))]
      · simp
  · congr 1
    funext c
    rw [highest_eq, ofReal_max0]
  · rw [playLaw_eq]
    let g : (ProcurementPoA.DeterministicCap.Suppliers n → ℝ × ℝ) ≃ᵐ
        (ProcurementPoA.DeterministicCap.Suppliers n → ℝ × ℝ) :=
      MeasurableEquiv.piCongrRight
        (fun _ => MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.subLeft T))
    have hg : (fun x : ProcurementPoA.DeterministicCap.Suppliers n → ℝ × ℝ =>
        fun j => ((x j).1, T - (x j).2)) = ⇑g := rfl
    rw [hg, lintegral_map_equiv]
    congr 1
    funext x
    have hgx : ∀ j, g x j = ((x j).1, T - (x j).2) := fun j => rfl
    unfold ProcurementPoA.DeterministicCap.ValueAuction.welfare
    simp only [hgx]
    have hsel : (tau' T τ).select (fun j => T - (x j).2) = τ.select (fun j => (x j).2) := by
      simp only [tau', Kernel.comap_apply]
      congr 1
      funext j
      ring
    rw [hsel]
    have hlow : ∀ i, ProcurementPoA.DeterministicCap.lowest (fun i => (x i).2) ≤ (x i).2 :=
      fun i => Finset.inf'_le _ (Finset.mem_univ i)
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (x i).2 ≤ T
      · rw [if_pos (by linarith), ofReal_max0]
      · rw [if_neg (by linarith)]
        push Not at hi
        have hz : τ.select (fun j => (x j).2) {i} = 0 := by
          have hae := τ.lowest_only (fun j => (x j).2)
          rw [ae_iff] at hae
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
            (Finset.univ_nonempty (α := ProcurementPoA.DeterministicCap.Suppliers n))
            (fun j => (x j).2)
          apply measure_mono_null _ hae
          intro k hk
          rw [Set.mem_singleton_iff] at hk
          subst hk
          simp only [Set.mem_ofPred_eq, not_forall, not_le]
          refine ⟨j, ?_⟩
          have : ProcurementPoA.DeterministicCap.lowest (fun i => (x i).2) = (x j).2 := hj
          linarith
        rw [hz, mul_zero]
    · push Not at h
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      have := hlow i
      linarith
