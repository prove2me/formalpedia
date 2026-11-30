-- Prove2me | solution 1 for NUS.exists_high_anchor_sample
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:40:32.062444+00:00
-- url     : https://prove2.me/submissions/a169bf68-3e5a-4394-8864-91e7406be365

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_dd.hex_cf.Thm_NUS_DepartingSystem_exists_large_anchor_family
import Theorems.hex_dc.hex_b9.Thm_NUS_DepartingSystem_promoted_neighbor_of_direct
import Theorems.hex_b0.hex_84.Thm_NUS_DepartingSystem_promoted_neighbor_of_easy
import Theorems.hex_c7.hex_49.Thm_NUS_DepartingSystem_promoted_neighbor_of_proper
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
import Theorems.hex_87.hex_c9.Thm_NUS_common_cut
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution :
    ∃ (D₀ : ℝ) (m₀ : ℕ), 0 < D₀ ∧
      ∀ {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing} {C V : Type}
        [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
        (st : CompressionState S P C V) {M : ℤ}, st.CoreBound M → 1 ≤ M →
        (D : DepartingSystem P st.blocks) →
        max m₀ 16 ≤ Fintype.card V →
        (∀ i, ¬D.IsDirectAnchor i →
          Fintype.card V ≤ 8 * (D.easyLabels i).card ∨
          Fintype.card V ≤ 8 * (D.properTypes i).card) →
        ∃ T : Finset V, (T.card : ℝ) ≤ D₀ * Real.sqrt (Fintype.card V) ∧
          8 * ((st.promote T).isolatedLive (8 * M)).card ≤ Fintype.card V := by
  classical
  obtain ⟨D₀, m₀, hD₀, hcut⟩ := common_cut (1 / 8 : ℝ) (by norm_num)
  refine ⟨D₀, m₀, hD₀, ?_⟩
  intro p n S P C V _ _ _ _ st M hM hM1 D hm hall
  have hm0 : m₀ ≤ Fintype.card V := le_trans (le_max_left _ _) hm
  have hm16 : 16 ≤ Fintype.card V := le_trans (le_max_right _ _) hm
  by_cases hndex : ∃ i : V, ¬D.IsDirectAnchor i
  · obtain ⟨i₀, hi₀⟩ := hndex
    obtain ⟨F₀, hF₀card, hF₀j, hF₀τ, hF₀hit⟩ :=
      D.exists_large_anchor_family i₀ hm16 (hall i₀ hi₀)
    have hfamilies : ∀ i : V, ∃ F : Finset (Configuration V),
        (1 / 8 : ℝ) * Fintype.card V ≤ F.card ∧
        Set.InjOn Configuration.j (F : Set (Configuration V)) ∧
        Set.InjOn Configuration.τ (F : Set (Configuration V)) ∧
        (¬D.IsDirectAnchor i → ∀ T c, c ∈ F → Hits T c →
          D.SampleCoversAnchor i T) := by
      intro i
      by_cases hdi : D.IsDirectAnchor i
      · exact ⟨F₀, hF₀card, hF₀j, hF₀τ, fun h => (h hdi).elim⟩
      · obtain ⟨F, hc, hj, hτ, hhit⟩ :=
          D.exists_large_anchor_family i hm16 (hall i hdi)
        exact ⟨F, hc, hj, hτ, fun _ => hhit⟩
    choose Fam hFam using hfamilies
    let ev : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let 𝓕 : Fin (Fintype.card V) → Finset (Configuration V) :=
      fun k => Fam (ev.symm k)
    obtain ⟨T, hTcard, Bad, hBad, hhit⟩ :=
      hcut V inferInstance inferInstance (Fintype.card V) 𝓕 hm0 (le_refl _)
        (fun k => (hFam (ev.symm k)).1)
        (fun k => (hFam (ev.symm k)).2.1)
        (fun k => (hFam (ev.symm k)).2.2.1)
    refine ⟨T, hTcard, ?_⟩
    let Iso := (st.promote T).isolatedLive (8 * M)
    let emb : {v : V // v ∉ T} ↪ Fin (Fintype.card V) :=
      ⟨fun v => ev v.1, fun a b h => Subtype.ext (ev.injective h)⟩
    have hsub : Iso.image emb ⊆ Bad := by
      intro k hk
      obtain ⟨v, hvIso, rfl⟩ := Finset.mem_image.mp hk
      by_contra hkBad
      let i : V := v.1
      have hviso : ∀ y, ¬((st.promote T).unitGraph (8 * M)).Adj (some v) y := by
        simpa [Iso, CompressionState.isolatedLive] using hvIso
      by_cases hdi : D.IsDirectAnchor i
      · obtain ⟨j, hj⟩ := hdi
        obtain ⟨y, hy⟩ := D.promoted_neighbor_of_direct st hM hM1
          (anchorPair i j) hj T v.2
        exact hviso y hy
      · have hfamilyHit := hhit (ev i) hkBad
        obtain ⟨c, hcF, hcHit⟩ := hfamilyHit
        have hcF' : c ∈ Fam i := by simpa [𝓕] using hcF
        have hcover := (hFam i).2.2.2 hdi T c hcF' hcHit
        rcases hcover with ⟨j, hjEasy, hjT⟩ | ⟨j, hjProper, hjT, hu, huT, huν⟩
        · have heasy : IsEasyDeparture i j.1
              (D.liveType (anchorPair i j)) := by
            simpa only [DepartingSystem.easyLabels, Finset.mem_filter,
              Finset.mem_univ, true_and] using hjEasy
          obtain ⟨y, hy⟩ := D.promoted_neighbor_of_easy st hM hM1
            (anchorPair i j) heasy T v.2 hjT
          exact hviso y hy
        · have hproper : IsProperDeparture i j.1
              (D.liveType (anchorPair i j)) := by
            simpa only [DepartingSystem.properLabels, Finset.mem_filter,
              Finset.mem_univ, true_and] using hjProper
          obtain ⟨y, hy⟩ := D.promoted_neighbor_of_proper st hM hM1
            (anchorPair i j) hproper T v.2 hjT ⟨hu, huT, huν⟩
          exact hviso y hy
    have hcardImage : (Iso.image emb).card = Iso.card := by
      exact Finset.card_image_of_injective _ emb.injective
    have hle := Finset.card_le_card hsub
    rw [hcardImage] at hle
    exact le_trans (Nat.mul_le_mul_left 8 hle) hBad
  · push Not at hndex
    refine ⟨∅, ?_, ?_⟩
    · simp
      positivity
    · have hzero : ((st.promote (∅ : Finset V)).isolatedLive (8 * M)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hviso : ∀ y,
            ¬((st.promote (∅ : Finset V)).unitGraph (8 * M)).Adj (some v) y := by
          simpa [CompressionState.isolatedLive] using hv
        obtain ⟨j, hj⟩ := hndex v.1
        obtain ⟨y, hy⟩ := D.promoted_neighbor_of_direct st hM hM1
          (anchorPair v.1 j) hj ∅ v.2
        exact hviso y hy
      rw [hzero]
      simp
end NUS
