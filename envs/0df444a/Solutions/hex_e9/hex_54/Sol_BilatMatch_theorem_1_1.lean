-- Prove2me | solution 1 for BilatMatch.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T03:57:19.92617+00:00
-- url     : https://prove2.me/submissions/b7b0b924-2059-456b-9d3d-aa7bf1630ee2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_30.hex_bf.Thm_BilatMatch_lemma_B_9
import Theorems.hex_4e.hex_45.Thm_BilatMatch_lemma_B_6
import Theorems.hex_57.hex_87.Thm_BilatMatch_Supplement_theorem_3_9

open MeasureTheory Filter BilatMatch

/-- Conditioning a positive-mass part of a finite seller's reconstructed law
is finite atomic. Normalization of the *unconditioned* reconstructed law is
unnecessary for this assertion. -/
private theorem bm_finite_seller_class (α : ℝ) :
    BilatMatch.IsSellerClass α {μ | BilatMatch.IsFiniteSupport μ} := by
  classical
  intro μ hμ
  change BilatMatch.IsFiniteSupport μ at hμ
  let _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨s, hs⟩ := hμ.2
  obtain ⟨lo, hlo⟩ := s.finite_toSet.bddBelow
  obtain ⟨hi, hhi⟩ := s.finite_toSet.bddAbove
  refine ⟨⟨max (-lo) hi, ?_⟩, Or.inl hμ, ?_⟩
  · apply measure_mono_null _ hs
    intro x hx hxs
    apply hx
    have lower : -(max (-lo) hi) ≤ lo := by linarith only [le_max_left (-lo) hi]
    exact ⟨lower.trans (hlo hxs),
      (hhi hxs).trans (le_max_right _ _)⟩
  · intro κ _ hκ
    rw [BilatMatch.regularize, if_pos hμ] at hκ ⊢
    let R := BilatMatch.reconLaw α μ
    let K := (Finset.range (BilatMatch.nAtoms μ)).image (BilatMatch.reconCost α μ)
    have hRlt : R Set.univ < ⊤ := by
      dsimp only [R, BilatMatch.reconLaw]
      rw [Measure.finsetSum_apply]
      simpa only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.sum_lt_top]
        using (fun k (_ : k ∈ Finset.range (BilatMatch.nAtoms μ)) =>
          measure_lt_top μ {BilatMatch.sortedAtom μ k})
    have hRnull : R (↑K : Set ℝ)ᶜ = 0 := by
      dsimp only [R, BilatMatch.reconLaw]
      rw [Measure.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      have hmem : BilatMatch.reconCost α μ k ∈ K := Finset.mem_image_of_mem _ hk
      simp only [Measure.smul_apply, Measure.dirac_apply]
      have hn : BilatMatch.reconCost α μ k ∉ (↑K : Set ℝ)ᶜ := fun h => h hmem
      rw [Set.indicator_of_notMem hn, smul_zero]
    change BilatMatch.IsFiniteSupport (ProbabilityTheory.cond R κ)
    refine ⟨ProbabilityTheory.cond_isProbabilityMeasure_of_finite hκ.ne'
        ((measure_mono (Set.subset_univ κ)).trans_lt hRlt).ne, K, ?_⟩
    rw [ProbabilityTheory.cond_apply' K.finite_toSet.measurableSet.compl]
    simp only [measure_mono_null Set.inter_subset_right hRnull, mul_zero]

private theorem bm_finite_buyer_grid {μ : Measure ℝ} (hμ : IsFiniteSupport μ) :
    Supplement.IsGridApprox {ν | IsFiniteSupport ν} μ := by
  classical
  refine ⟨(bm_finite_seller_class 0 μ hμ).1, ?_⟩
  intro δ hδ
  obtain ⟨s, hs⟩ := hμ.2
  let G : Finset ℝ := insert 0 s
  have hG : ∀ᵐ t ∂μ, t ∈ G := by
    have hs' : ∀ᵐ t ∂μ, t ∈ (↑s : Set ℝ) := mem_ae_iff.mpr hs
    filter_upwards [hs'] with t ht using Finset.mem_insert_of_mem ht
  have hfix (t : ℝ) (ht : t ∈ G) : floorTo (↑G) t = t := by
    let g : IsGreatest {d : ℝ | d ∈ G ∧ d ≤ t} t :=
      ⟨⟨ht, le_rfl⟩, fun _ hd => hd.2⟩
    exact g.isLUB.csSup_eq ⟨t, g.1⟩
  refine ⟨G, ⟨0, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · filter_upwards [hG] with t ht
    exact ⟨⟨t, ht, le_rfl⟩, by simpa [hfix t ht] using hδ.le⟩
  · have heq : floorTo (↑G) =ᵐ[μ] id := by
      filter_upwards [hG] with t ht using hfix t ht
    change IsFiniteSupport (μ.map (floorTo (↑G)))
    rwa [Measure.map_congr heq, Measure.map_id]

private theorem bm_finite_market (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbil : ∀ GB GS : Measure ℝ, IsFiniteSupport GB → IsFiniteSupport GS →
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  apply BilatMatch.lemma_B_6 α β hα hβ I hI hfin
  intro GB GS hB hS
  let J : Market B S := { I with buyerLaw := GB, sellerLaw := GS }
  change FB J < ⊤ → _
  intro hJfin
  have hJ : J.IsValid :=
    ⟨hI.family_matching, hI.family_nonempty, hI.family_downward,
     fun i => (hB i).1, fun j => (hS j).1⟩
  let C : Set (Measure ℝ) := {μ | IsFiniteSupport μ}
  have hBC : IsBuyerClass C := fun _ hF => ⟨hF, fun _ hG _ => hG⟩
  exact Supplement.theorem_3_9 α β hα hβ C C (bm_finite_seller_class α) hBC
    (fun GB hGB GS hGS => hbil GB GS hGB hGS) J hJ hJfin hS
    (fun i => bm_finite_buyer_grid (hB i))


private theorem bm_exhaust (T : Type*) [Countable T] :
    ∃ F : ℕ → Finset T, Monotone F ∧ ∀ t, ∃ n, t ∈ F n := by
  classical
  let K := (Set.to_countable (Set.univ : Set T)).finiteExhaustion
  refine ⟨fun n => (K.finite n).toFinset, ?_, ?_⟩
  · intro m n h t ht
    exact (K.finite n).mem_toFinset.mpr (K.mono h ((K.finite m).mem_toFinset.mp ht))
  · intro t
    have ht : t ∈ ⋃ n, K n := by simp
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
    exact ⟨n, (K.finite n).mem_toFinset.mpr hn⟩

private theorem bm_restrict_valid {B S : Type*} {I : BilatMatch.Market B S}
    (hI : I.IsValid) (b : Set B) (s : Set S) : (I.restrict b s).IsValid := by
  classical
  refine ⟨?_, ?_, ?_, (fun i => hI.buyerLaw_prob i.val), (fun j => hI.sellerLaw_prob j.val)⟩
  · intro M hM
    obtain ⟨hsub, hpair⟩ := hI.family_matching _ hM
    constructor
    · intro e he
      exact hsub (Set.mem_image_of_mem _ he)
    · intro e he f hf heq
      have hab := hpair _ (Set.mem_image_of_mem _ he) _ (Set.mem_image_of_mem _ hf)
        (heq.imp (congrArg Subtype.val) (congrArg Subtype.val))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
  · obtain ⟨M, hM⟩ := hI.family_nonempty
    refine ⟨∅, ?_⟩
    change Prod.map Subtype.val Subtype.val '' (∅ : Set (b × s)) ∈ I.family
    rw [Set.image_empty]
    exact hI.family_downward M hM ∅ (Set.empty_subset _)
  · intro M hM N hNM
    exact hI.family_downward _ hM _ (Set.image_mono hNM)

open BilatMatch in
theorem solution (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbil : ∀ GB GS : Measure ℝ, IsFiniteSupport GB → IsFiniteSupport GS →
      ((β * (FB (bilateral GB GS)).toReal : ℝ) : EReal) ≤ Valpha (bilateral GB GS) α)
    {B S : Type*} [Countable B] [Countable S] (I : Market B S) (hI : I.IsValid)
    (hfin : FB I < ⊤) :
    ((β * (FB I).toReal : ℝ) : EReal) ≤ Valpha I α := by
  classical
  obtain ⟨Bn, hBm, hBx⟩ := bm_exhaust B
  obtain ⟨Sn, hSm, hSx⟩ := bm_exhaust S
  obtain ⟨⟨hmono, hlim⟩, _, hlo⟩ :=
    BilatMatch.lemma_B_9 I hI hfin Bn Sn hBm hSm hBx hSx
  apply le_of_tendsto' (EReal.tendsto_coe.mpr
    (tendsto_const_nhds.mul ((ENNReal.tendsto_toReal hfin.ne).comp hlim)))
  intro n
  exact (bm_finite_market α β hα hβ hbil
    (I.restrict (Bn n : Set B) (Sn n : Set S))
    (bm_restrict_valid hI _ _) (lt_of_le_of_lt (hmono.ge_of_tendsto hlim n) hfin)).trans
    ((hlo n).1 α hα)
