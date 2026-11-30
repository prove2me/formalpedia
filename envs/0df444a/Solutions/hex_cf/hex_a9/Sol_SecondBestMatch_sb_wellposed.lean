-- Prove2me | solution 1 for SecondBestMatch.sb_wellposed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:26:22.598913+00:00
-- url     : https://prove2.me/submissions/edd730b1-7fab-47b7-8d80-75467d28544a

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_be.hex_09.Def_SecondBestMatch_IsSBFeasible
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch.INFRAAux2

theorem ae_unitCube {B S : Type*} [Fintype B] [Fintype S] (m : Market B S)
    (hm : IsUnitMarket m) : ∀ᵐ t ∂typeMeasure m, InUnitCube t := by
  have hv := hm.1
  haveI hBp : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  haveI hSp : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  haveI : IsProbabilityMeasure (buyerMeasure m) := by unfold buyerMeasure; infer_instance
  haveI : IsProbabilityMeasure (sellerMeasure m) := by unfold sellerMeasure; infer_instance
  have mpb : ∀ i, MeasurePreserving (fun t : Profile B S => t.1 i) (typeMeasure m) (m.buyerLaw i) := by
    intro i
    have h1 : MeasurePreserving Prod.fst ((buyerMeasure m).prod (sellerMeasure m)) (buyerMeasure m) :=
      measurePreserving_fst
    have h2 : MeasurePreserving (Function.eval i) (buyerMeasure m) (m.buyerLaw i) :=
      measurePreserving_eval _ i
    exact h2.comp h1
  have mps : ∀ j, MeasurePreserving (fun t : Profile B S => t.2 j) (typeMeasure m) (m.sellerLaw j) := by
    intro j
    have h1 : MeasurePreserving Prod.snd ((buyerMeasure m).prod (sellerMeasure m)) (sellerMeasure m) :=
      measurePreserving_snd
    have h2 : MeasurePreserving (Function.eval j) (sellerMeasure m) (m.sellerLaw j) :=
      measurePreserving_eval _ j
    exact h2.comp h1
  have hunit : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], IsSupportedOnUnit μ →
      ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    intro μ _ hu
    have : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact hu
    rw [ae_iff]; simpa [Set.compl_def] using this
  have hb : ∀ᵐ t ∂typeMeasure m, ∀ i, t.1 i ∈ Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun i => (mpb i).quasiMeasurePreserving.ae (hunit _ (hm.2.1 i))
  have hs : ∀ᵐ t ∂typeMeasure m, ∀ j, t.2 j ∈ Icc (0 : ℝ) 1 :=
    ae_all_iff.2 fun j => (mps j).quasiMeasurePreserving.ae (hunit _ (hm.2.2 j))
  filter_upwards [hb, hs] with t h1 h2 using ⟨h1, h2⟩

theorem empty_mem {B S : Type*} (m : Market B S) (hm : m.IsValid) :
    (∅ : Finset (B × S)) ∈ m.family := by
  obtain ⟨M, hM⟩ := hm.family_nonempty
  exact hm.family_downward M hM ∅ (Finset.empty_subset _)

end SecondBestMatch.INFRAAux2

open SecondBestMatch SecondBestMatch.INFRAAux2 in
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) :
    (∃ A : Mechanism B S, IsSBFeasible m A ∧ ordGFT m A.alloc = 0) ∧
      ∀ A : Mechanism B S, IsSBFeasible m A → ordGFT m A.alloc ≤ (m.edges.card : ℝ) := by
  classical
  have hv := hm.1
  haveI hBp : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  haveI hSp : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  haveI : IsProbabilityMeasure (buyerMeasure m) := by unfold buyerMeasure; infer_instance
  haveI : IsProbabilityMeasure (sellerMeasure m) := by unfold sellerMeasure; infer_instance
  haveI : IsProbabilityMeasure (typeMeasure m) := by unfold typeMeasure; infer_instance
  have he := empty_mem m hv
  refine ⟨?_, ?_⟩
  · let A0 : Mechanism B S :=
      ⟨fun _ M => if M = ∅ then 1 else 0, fun _ _ => 0, fun _ _ => 0⟩
    have hep : ∀ t e, edgeProb m A0.alloc t e = 0 := by
      intro t e
      unfold edgeProb
      refine Finset.sum_eq_zero fun M hM => ?_
      rw [Finset.mem_filter] at hM
      have : M ≠ ∅ := fun h => by rw [h] at hM; simp at hM
      simp [A0, this]
    have hbs : ∀ i z, interimBuyerService m A0.alloc i z = 0 := by
      intro i z; unfold interimBuyerService buyerService; simp [hep]
    have hss : ∀ j z, interimSellerService m A0.alloc j z = 0 := by
      intro j z; unfold interimSellerService sellerService; simp [hep]
    have hp : ∀ i z, interimPay m A0 i z = 0 := by intro i z; simp [interimPay, A0]
    have hr : ∀ j z, interimRecv m A0 j z = 0 := by intro j z; simp [interimRecv, A0]
    refine ⟨A0, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro M; exact measurable_const
    · intro t _ M; simp only [A0]; split_ifs <;> norm_num
    · intro t _ M hM
      have : M ≠ ∅ := fun h => hM (h ▸ he)
      simp [A0, this]
    · intro t _
      simp only [A0]
      rw [Finset.sum_ite_eq' m.family (∅ : Finset (B × S)) (fun _ => (1:ℝ))]
      simp [he]
    · intro i; simp [A0]
    · intro i _ _; simp [A0]
    · intro j; simp [A0]
    · intro j _ _; simp [A0]
    · refine ⟨fun i v _ z _ => ?_, fun j c _ w _ => ?_⟩
      · simp [hbs, hp]
      · simp [hss, hr]
    · refine ⟨fun i v _ => ?_, fun j c _ => ?_⟩
      · simp [hbs, hp]
      · simp [hss, hr]
    · intro t _; simp [A0]
    · unfold ordGFT; simp [hep]
  · rintro A ⟨hadm, -, -, -⟩
    unfold ordGFT
    set f : Profile B S → ℝ := fun t => ∑ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m A.alloc t e
    have hpt : ∀ᵐ t ∂typeMeasure m, f t ≤ (m.edges.card : ℝ) := by
      filter_upwards [ae_unitCube m hm] with t ht
      have hb : ∀ e ∈ m.edges, (t.1 e.1 - t.2 e.2) * edgeProb m A.alloc t e ≤ 1 := by
        intro e _
        have h0 : 0 ≤ edgeProb m A.alloc t e :=
          Finset.sum_nonneg fun M _ => hadm.alloc_nonneg t ht M
        have h1 : edgeProb m A.alloc t e ≤ 1 := by
          rw [← hadm.alloc_sum t ht]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun M _ _ => hadm.alloc_nonneg t ht M)
        have hv1 := (ht.1 e.1).2
        have hc0 := (ht.2 e.2).1
        nlinarith
      calc f t ≤ ∑ e ∈ m.edges, (1 : ℝ) := Finset.sum_le_sum hb
        _ = m.edges.card := by simp
    by_cases hi : Integrable f (typeMeasure m)
    · calc ∫ t, f t ∂typeMeasure m ≤ ∫ _t, (m.edges.card : ℝ) ∂typeMeasure m :=
            integral_mono_ae hi (integrable_const _) hpt
        _ = m.edges.card := by simp
    · rw [integral_undef hi]; positivity
