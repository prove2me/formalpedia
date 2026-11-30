-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.isVB_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:00:29.414215+00:00
-- url     : https://prove2.me/submissions/71af85eb-7515-42ae-9f4b-395d1bba34e2

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Theorems.hex_e5.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_spec
import Theorems.hex_83.hex_77.Thm_GlobalTheory_CompanionTheory_Ar_LatModel_dominates_regAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {X' : Scheme.{0}} {Ω' : Type} [Field Ω'] {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {F : Type} [AddCommGroup F] [Module Ω' F] {f : X' ⟶ X} {i : Ω →+* Ω'}
    (h : Dominates ξ' ξ f i) (j : E →+ F) (hj : ∀ (a : Ω) e, j (a • e) = i a • j e)
    (hli : ∀ {r : ℕ} (b : Fin r → E), LinearIndependent Ω b → LinearIndependent Ω' (j ∘ b))
    {L : Lat ξ E} {r : ℕ} {V : Submodule Ω E} (hL : L.IsVB r V) :
    (L.pull ξ' f j).IsVB r (Submodule.span Ω' (j '' V)) := by
  intro p' _
  obtain ⟨U, hU, b, rfl, hb⟩ := hL ⟨f p'.1, dominates_spec h p'⟩ trivial
  refine ⟨f ⁻¹ᵁ U, hU, j ∘ b, ?_, fun q _ hq => ⟨hli b (hb _ trivial hU).1, ?_⟩⟩
  · apply le_antisymm
    · refine Submodule.span_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨b k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨e, he, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he
      rw [map_sum]
      exact Submodule.sum_mem _ fun k _ => by
        rw [hj]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · have hq' := (hb ⟨f q.1, dominates_spec h q⟩ trivial hq).2
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨hs, e, he, rfl⟩
      rw [hq'] at he
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he
      rw [map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      have : j (c k • b k) = (⟨i (c k), dominates_regAt h q hs (c k).2⟩ : regAt ξ' q) • j (b k) := hj _ _
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · refine Submodule.span_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨dominates_spec h q, b k, hq' ▸ Submodule.subset_span ⟨k, rfl⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.LatModel
