-- Prove2me | solution 1 for SetOptLattice.Existence.Supplement.proposition_4_11
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:10.159418+00:00
-- url     : https://prove2.me/submissions/1d3be301-7ae6-4cf0-ab44-59f87262570c

import Mathlib
import Definitions.hex_79.hex_ae.Def_SetOptLattice_Existence_Supplement_WellPosedness

open SetOptLattice
open SetOptLattice.Existence
open SetOptLattice.Existence.Supplement

/-- Proposition 4.11, p. 27, together with its immediately following Min-plus variant.
The variant is stated under both readings of "Min (f, ε, Ψ) is replaced by Min (f, ε+, Ψ)":
only the positive-tolerance family replaced (fourth conjunct), and also the ε = 0 instance
replaced, i.e. Min (f, 0+, Ψ) nonempty, a (0+, Ψ)-solution, and the Min-plus limit (last conjunct). -/
theorem solution {X Z : Type*} [Preorder Z]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [T2Space X]
    (Ψ : Set (Z → EReal)) (hΨ : ∀ ψ ∈ Ψ, Monotone ψ)
    (f : X → Set Z) (hf : ∀ x, IsPsiClosed Ψ (f x))
    (hwp : IsWellPosed Ψ f) :
    (MinSet Ψ f 0).Nonempty ∧ IsSolution Ψ f 0 (MinSet Ψ f 0) ∧
      HausdorffConverges (MinSet Ψ f) (MinSet Ψ f 0) ∧
      HausdorffConverges (MinPlusSet Ψ f) (MinSet Ψ f 0) ∧
      ((MinPlusSet Ψ f 0).Nonempty ∧ IsPlusSolution Ψ f 0 (MinPlusSet Ψ f 0) ∧
        HausdorffConverges (MinPlusSet Ψ f) (MinPlusSet Ψ f 0)) := by
          classical
          open scoped Pointwise in
          -- monotonicity of the tolerance bound
          have hEB : ∀ (a : EReal) (ε ε' : ℝ), 0 ≤ ε → ε ≤ ε' → epsBound a ε ≤ epsBound a ε' := by
            intro a ε ε' h0 h1
            unfold epsBound
            split_ifs with ha he he'
            · exact le_rfl
            · exact bot_le
            · rename_i he2; exact absurd (le_antisymm (he2 ▸ h1) h0) he
            · have hεpos : 0 < ε := lt_of_le_of_ne h0 (Ne.symm he)
              have : 1 / ε' ≤ 1 / ε := one_div_le_one_div_of_le hεpos h1
              exact EReal.coe_le_coe_iff.2 (by rw [neg_div, neg_div]; exact neg_le_neg this)
            · exact add_le_add_right (EReal.coe_le_coe_iff.2 h1) _
          have hMinMono : ∀ ε ε' : ℝ, 0 ≤ ε → ε ≤ ε' → MinSet Ψ f ε ⊆ MinSet Ψ f ε' := by
            intro ε ε' h0 h1 x hx
            obtain ⟨ψ, hψ, hle⟩ := hx
            exact ⟨ψ, hψ, hle.trans (hEB _ _ _ h0 h1)⟩
          have hPlusMono : ∀ ε ε' : ℝ, 0 ≤ ε → ε ≤ ε' → MinPlusSet Ψ f ε ⊆ MinPlusSet Ψ f ε' := by
            intro ε ε' h0 h1 x hx δ hδ
            obtain ⟨ψ, hψ, hle⟩ := hx δ hδ
            exact ⟨ψ, hψ, hle.trans (hEB _ _ _ (by linarith) (by linarith))⟩
          have hMinPlus : ∀ ε : ℝ, 0 ≤ ε → MinSet Ψ f ε ⊆ MinPlusSet Ψ f ε := by
            intro ε h0 x hx δ hδ
            obtain ⟨ψ, hψ, hle⟩ := hx
            exact ⟨ψ, hψ, hle.trans (hEB _ _ _ h0 (by linarith))⟩
          have hPlusMin : ∀ ε : ℝ, 0 < ε → MinPlusSet Ψ f ε ⊆ MinSet Ψ f (2 * ε) := by
            intro ε h0 x hx
            obtain ⟨ψ, hψ, hle⟩ := hx ε h0
            exact ⟨ψ, hψ, by rw [two_mul]; exact hle⟩
          have hclMono : ∀ D D' : Set Z, D ⊆ D' → clPsi Ψ D ⊆ clPsi Ψ D' := by
            intro D D' h z hz ψ hψ
            exact (biInf_mono h).trans (hz ψ hψ)
          have hInfMono : ∀ M M' : Set X, M ⊆ M' → ∀ ψ, infExt ψ (infImage Ψ f M') ≤ infExt ψ (infImage Ψ f M) := by
            intro M M' h ψ
            unfold infImage latInf
            exact biInf_mono (hclMono _ _ (Set.sUnion_mono (Set.image_mono h)))
          obtain ⟨M0, hM0⟩ := hwp.1
          have hM0' : IsSolution Ψ f 0 M0 := hM0
          have hne : (MinSet Ψ f 0).Nonempty := hM0'.1.1.mono hM0'.2
          have hsol : IsSolution Ψ f 0 (MinSet Ψ f 0) :=
            ⟨⟨hne, fun ψ hψ => (hInfMono _ _ hM0'.2 ψ).trans (hM0'.1.2 ψ hψ)⟩, subset_rfl⟩
          -- key upper estimate
          have hkey : ∀ U ∈ nhds (0 : X), ∃ ε0 : ℝ, 0 < ε0 ∧ MinSet Ψ f ε0 ⊆ MinSet Ψ f 0 + U := by
            intro U hU
            by_contra hcon
            push Not at hcon
            have h' : ∀ ε : ℝ, 0 < ε → ∃ x, x ∈ MinSet Ψ f ε ∧ x ∉ MinSet Ψ f 0 + U := by
              intro ε hε
              exact Set.not_subset.1 (hcon ε hε)
            haveI : Nonempty X := ⟨hne.some⟩
            choose! x hxmem hxnot using h'
            let A : ℝ → Set X := fun ε => MinSet Ψ f 0 ∪ {x ε}
            let F : Filter (Set X) := Filter.map A (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            have hFne : F.NeBot := by infer_instance
            have hFmin : IsMinimizingFilter Ψ f F := by
              intro ε hε
              show {M | IsSolution Ψ f ε M} ∈ F
              rw [Filter.mem_map]
              filter_upwards [Ioo_mem_nhdsGT hε] with ε' hε'
              have hsub : A ε' ⊆ MinSet Ψ f ε := by
                refine Set.union_subset (hMinMono _ _ le_rfl hε.le) ?_
                rw [Set.singleton_subset_iff]
                exact hMinMono _ _ hε'.1.le hε'.2.le (hxmem ε' hε'.1)
              refine ⟨⟨⟨hne.some, Or.inl hne.some_mem⟩, fun ψ hψ => ?_⟩, hsub⟩
              exact ((hInfMono _ _ Set.subset_union_left ψ).trans (hsol.1.2 ψ hψ)).trans
                (hEB _ _ _ le_rfl hε.le)
            obtain ⟨N, hN, G, hGne, hGF, hGH⟩ := hwp.2 F hFne hFmin
            have hNsol : IsSolution Ψ f 0 N := hN
            have himg : A '' Set.Ioi 0 ∈ G := hGF (Filter.image_mem_map self_mem_nhdsWithin)
            obtain ⟨B, ⟨hB1, _⟩, ε, hε, rfl⟩ := ((hGH U hU).and himg).exists
            apply hxnot ε hε
            have : x ε ∈ N + U := hB1 (Or.inr rfl)
            exact Set.add_subset_add_right hNsol.2 this
          have hzero : ∀ (A : Set X) (U : Set X), U ∈ nhds (0 : X) → A ⊆ A + U := by
            intro A U hU a ha
            exact ⟨a, ha, 0, mem_of_mem_nhds hU, add_zero a⟩
          refine ⟨hne, hsol, ?_, ?_, ⟨hne.mono (hMinPlus 0 le_rfl), ?_, ?_⟩⟩
          · intro U hU
            obtain ⟨ε0, hε0, hsub⟩ := hkey U hU
            filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
            exact ⟨(hMinMono _ _ hε.1.le hε.2.le).trans hsub,
              (hMinMono _ _ le_rfl hε.1.le).trans (hzero _ U hU)⟩
          · intro U hU
            obtain ⟨ε0, hε0, hsub⟩ := hkey U hU
            filter_upwards [Ioo_mem_nhdsGT (half_pos hε0)] with ε hε
            refine ⟨(hPlusMin ε hε.1).trans ((hMinMono _ _ (by linarith [hε.1]) (by linarith [hε.2])).trans hsub), ?_⟩
            exact ((hMinPlus 0 le_rfl).trans (hPlusMono _ _ le_rfl hε.1.le)).trans (hzero _ U hU)
          · exact ⟨⟨hne.mono (hMinPlus 0 le_rfl), fun ψ hψ =>
              (hInfMono _ _ (hMinPlus 0 le_rfl) ψ).trans (hsol.1.2 ψ hψ)⟩, subset_rfl⟩
          · intro U hU
            obtain ⟨ε0, hε0, hsub⟩ := hkey U hU
            filter_upwards [Ioo_mem_nhdsGT (half_pos hε0)] with ε hε
            refine ⟨(hPlusMin ε hε.1).trans ((hMinMono _ _ (by linarith [hε.1]) (by linarith [hε.2])).trans
              (hsub.trans (Set.add_subset_add_right (hMinPlus 0 le_rfl)))), ?_⟩
            exact (hPlusMono _ _ le_rfl hε.1.le).trans (hzero _ U hU)
