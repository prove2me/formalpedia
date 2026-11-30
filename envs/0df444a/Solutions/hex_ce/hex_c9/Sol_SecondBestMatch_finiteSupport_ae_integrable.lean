-- Prove2me | solution 1 for SecondBestMatch.finiteSupport_ae_integrable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:29:18.054151+00:00
-- url     : https://prove2.me/submissions/a4b6f974-3b69-489d-ba9b-73e06dcc0f42

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_63.hex_48.Def_SecondBestMatch_IsFiniteSupportMarket
import Definitions.hex_06.hex_8b.Def_SecondBestMatch_IsSupportProfile
import Definitions.hex_d4.hex_18.Def_SecondBestMatch_InUnitCube

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch.INFRAAux

theorem law_good (μ : Measure ℝ) [IsProbabilityMeasure μ] (hu : IsSupportedOnUnit μ)
    (hf : IsFiniteSupportLaw μ) :
    ∃ A : Finset ℝ, (∀ x ∈ A, x ∈ atoms μ ∧ x ∈ Icc (0 : ℝ) 1) ∧ ∀ᵐ x ∂μ, x ∈ A := by
  classical
  obtain ⟨s, hs⟩ := hf
  refine ⟨s.filter (fun x => 0 < μ {x} ∧ x ∈ Icc (0 : ℝ) 1), fun x hx => ?_, ?_⟩
  · rw [Finset.mem_filter] at hx; exact ⟨hx.2.1, hx.2.2⟩
  have h1 : ∀ᵐ x ∂μ, x ∈ s := by
    rw [ae_iff]; simpa [Set.compl_def] using hs
  have h2 : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 := by
    have : μ (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact hu
    rw [ae_iff]; simpa [Set.compl_def] using this
  have h3 : ∀ y ∈ s, ∀ᵐ x ∂μ, (μ {y} = 0 → x ≠ y) := by
    intro y _
    by_cases hy : μ {y} = 0
    · rw [ae_iff]
      refine measure_mono_null (fun x hx => ?_) hy
      by_contra hne
      exact hx (fun _ => hne)
    · exact Filter.Eventually.of_forall (fun x h => absurd h hy)
  have h3' : ∀ᵐ x ∂μ, ∀ y ∈ s, (μ {y} = 0 → x ≠ y) := (Finset.eventually_all _).2 h3
  filter_upwards [h1, h2, h3'] with x hx1 hx2 hx3
  rw [Finset.mem_filter]
  refine ⟨hx1, ?_, hx2⟩
  rcases (zero_le : (0:ENNReal) ≤ μ {x}).lt_or_eq with h | h
  · exact h
  · exact absurd rfl (hx3 x hx1 h.symm)

end SecondBestMatch.INFRAAux

open SecondBestMatch SecondBestMatch.INFRAAux in
theorem solution {B S : Type*} [Fintype B] [Fintype S] (m : Market B S)
    (hm : IsUnitMarket m) (hfs : IsFiniteSupportMarket m) :
    (∀ᵐ t ∂typeMeasure m, IsSupportProfile m t ∧ InUnitCube t) ∧
      ∀ f : Profile B S → ℝ, Integrable f (typeMeasure m) := by
  classical
  have hv := hm.1
  haveI hBp : ∀ i, IsProbabilityMeasure (m.buyerLaw i) := fun i => (hv.buyerLaw_valid i).1
  haveI hSp : ∀ j, IsProbabilityMeasure (m.sellerLaw j) := fun j => (hv.sellerLaw_valid j).1
  haveI : IsProbabilityMeasure (buyerMeasure m) := by unfold buyerMeasure; infer_instance
  haveI : IsProbabilityMeasure (sellerMeasure m) := by unfold sellerMeasure; infer_instance
  haveI : IsProbabilityMeasure (typeMeasure m) := by unfold typeMeasure; infer_instance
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
  choose AB hAB haeB using fun i => law_good (m.buyerLaw i) (hm.2.1 i) (hfs.1 i)
  choose AS hAS haeS using fun j => law_good (m.sellerLaw j) (hm.2.2 j) (hfs.2 j)
  have hgood : ∀ᵐ t ∂typeMeasure m, (∀ i, t.1 i ∈ AB i) ∧ ∀ j, t.2 j ∈ AS j := by
    have hb : ∀ᵐ t ∂typeMeasure m, ∀ i, t.1 i ∈ AB i :=
      ae_all_iff.2 fun i => (mpb i).quasiMeasurePreserving.ae (haeB i)
    have hs : ∀ᵐ t ∂typeMeasure m, ∀ j, t.2 j ∈ AS j :=
      ae_all_iff.2 fun j => (mps j).quasiMeasurePreserving.ae (haeS j)
    filter_upwards [hb, hs] with t h1 h2 using ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood] with t ht
    exact ⟨⟨fun i => (hAB i _ (ht.1 i)).1, fun j => (hAS j _ (ht.2 j)).1⟩,
      fun i => (hAB i _ (ht.1 i)).2, fun j => (hAS j _ (ht.2 j)).2⟩
  · intro f
    let T : Finset (Profile B S) := (Fintype.piFinset AB) ×ˢ (Fintype.piFinset AS)
    let g : Profile B S → ℝ := fun t => ∑ s ∈ T, (Set.indicator {s} (fun _ => f s) t)
    have hg : Integrable g (typeMeasure m) := by
      refine integrable_finsetSum _ (fun s _ => ?_)
      exact (integrable_const (f s)).indicator (measurableSet_singleton s)
    refine hg.congr ?_
    filter_upwards [hgood] with t ht
    have htT : t ∈ T := by
      simp only [T, Finset.mem_product, Fintype.mem_piFinset]; exact ht
    simp only [g]
    rw [Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      rw [Set.indicator_of_notMem]
      simp only [Set.mem_singleton_iff]; exact fun h => hb h.symm
    · intro h; exact absurd htT h
