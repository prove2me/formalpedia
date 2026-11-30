-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.i_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:29:59.135324+00:00
-- url     : https://prove2.me/submissions/499fcd83-191b-475b-ab1b-b8c737647065

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_a0.hex_97.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IAlgebra
import Theorems.hex_03.hex_35.Thm_PositivityTheory_UnitarySelfGeneration_ialg_one
import Theorems.hex_e3.hex_a5.Thm_PositivityTheory_UnitarySelfGeneration_ialg_mul
import Theorems.hex_e5.hex_d3.Thm_PositivityTheory_UnitarySelfGeneration_ialg_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)), IsMultiProjPrime P → (∀ a, IsLineIso P a a 1 1) ∧ (∀ a b f g, IsLineIso P a b f g → IsLineIso P b a g f) ∧ (∀ a b c f g f' g', IsLineIso P a b f g → IsLineIso P b c f' g' → IsLineIso P a c (f * f') (g * g')) ∧ (∀ a b a' b' f g f' g', IsLineIso P a b f g → IsLineIso P a' b' f' g' → IsLineIso P (a + a') (b + b') (f * f') (g * g')) ∧ ∀ (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (κ : K → K') (v : (Σ k, ι k) → Σ k, ι' k) (P' : Ideal (MRing ι')), IsBlockMap κ v → imageZ v P' = P → ∀ a b f g, IsLineIso P a b f g → IsLineIso P' (pullDeg κ a) (pullDeg κ b) (rename v f) (rename v g) := by
  intro K _ ι _ P hP
  have hp : P.IsPrime := hP.1
  have tens : ∀ f g f' g' : MRing ι, UnitRatio P f g → UnitRatio P f' g' → UnitRatio P (f * f') (g * g') := by
    rintro f g f' g' ⟨hf, hg, h⟩ ⟨hf', hg', h'⟩
    refine ⟨fun hh => (hp.mem_or_mem hh).elim hf hf', fun hh => (hp.mem_or_mem hh).elim hg hg',
      fun W hW hPW hr => ?_⟩
    obtain ⟨u, v, hu, hv, huv⟩ := h W hW hPW hr
    obtain ⟨u', v', hu', hv', huv'⟩ := h' W hW hPW hr
    refine ⟨u * u', v * v', fun hh => (hW.mem_or_mem hh).elim hu hu', fun hh => (hW.mem_or_mem hh).elim hv hv', ?_⟩
    have := P.add_mem (P.mul_mem_left (u' * f') huv) (P.mul_mem_left (v * g) huv')
    convert this using 1
    ring
  refine ⟨fun a => ⟨⟨0, 0, ialg_one, ialg_one, by simp⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 : MRing ι) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
    exact ⟨h1, h1, fun W hW _ _ => ⟨1, 1, (Ideal.ne_top_iff_one W).1 hW.ne_top,
      (Ideal.ne_top_iff_one W).1 hW.ne_top, by simp⟩⟩
  · rintro a b f g ⟨⟨α, γ, h1, h2, h3⟩, hf, hg, h⟩
    refine ⟨⟨γ, α, h2, h1, fun k => by linarith [h3 k]⟩, hg, hf, fun W hW hPW hr => ?_⟩
    obtain ⟨u, v, hu, hv, huv⟩ := h W hW hPW hr
    exact ⟨v, u, hv, hu, by simpa using P.neg_mem huv⟩
  · rintro a b c f g f' g' ⟨⟨α, γ, h1, h2, h3⟩, h⟩ ⟨⟨α', γ', h1', h2', h3'⟩, h'⟩
    refine ⟨⟨α + α', γ + γ', ialg_mul h1 h1', ialg_mul h2 h2', fun k => ?_⟩, tens _ _ _ _ h h'⟩
    simp only [Pi.add_apply, Nat.cast_add]
    linarith [h3 k, h3' k]
  · rintro a b a' b' f g f' g' ⟨⟨α, γ, h1, h2, h3⟩, h⟩ ⟨⟨α', γ', h1', h2', h3'⟩, h'⟩
    refine ⟨⟨α + α', γ + γ', ialg_mul h1 h1', ialg_mul h2 h2', fun k => ?_⟩, tens _ _ _ _ h h'⟩
    simp only [Pi.add_apply, Nat.cast_add]
    linarith [h3 k, h3' k]
  · rintro K' _ ι' _ κ v P' hv rfl a b f g ⟨⟨α, γ, h1, h2, h3⟩, hf, hg, h⟩
    refine ⟨⟨Function.extend κ α 0, Function.extend κ γ 0, ialg_rename hv h1, ialg_rename hv h2, fun k' => ?_⟩,
      hf, hg, fun W hW hPW hr => ?_⟩
    · unfold pullDeg
      by_cases hk : ∃ k, κ k = k'
      · obtain ⟨k, rfl⟩ := hk
        simp only [hv.1.extend_apply]
        exact h3 k
      · simp only [Function.extend_apply' _ _ _ hk]
        simp
    · have hr' : IsRelevant (imageZ v W) := by
        intro k
        obtain ⟨i, hi⟩ := hr (κ k)
        obtain ⟨⟨k₀, j⟩, hq⟩ := hv.2.2.2 ⟨κ k, i⟩ ⟨k, rfl⟩
        have hk : κ k₀ = κ k := by
          have := hv.2.2.1 ⟨k₀, j⟩
          rw [hq] at this
          exact this.symm
        obtain rfl := hv.1 hk
        refine ⟨j, fun hh => hi ?_⟩
        have : rename v (X ⟨k₀, j⟩ : MRing ι) ∈ W := hh
        rwa [rename_X, hq] at this
      obtain ⟨u, w, hu, hw, huw⟩ := h (imageZ v W) (Ideal.comap_isPrime _ W) (Ideal.comap_mono hPW) hr'
      refine ⟨rename v u, rename v w, hu, hw, ?_⟩
      have : rename v (u * f - w * g) ∈ P' := huw
      simpa using this
end PositivityTheory.UnitarySelfGeneration
