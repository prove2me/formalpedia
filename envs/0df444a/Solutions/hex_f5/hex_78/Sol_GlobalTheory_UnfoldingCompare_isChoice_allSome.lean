-- Prove2me | solution 1 for GlobalTheory.UnfoldingCompare.isChoice_allSome
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:56:34.461382+00:00
-- url     : https://prove2.me/submissions/2c0c6b09-e911-42c0-8841-dc704ccf6e7d

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnfoldingCompare
open NumberField MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped ENNReal TensorProduct
namespace GlobalTheory.UnfoldingCompare
theorem _root_.solution {α β : Type} (P : β → Prop) (T : β → (α → Prop) → Prop)
    (h : ∀ b, IsChoice (T b)) : IsChoice fun K => AllSome P fun b => T b K := by
  choose S hS hne using h
  refine ⟨{f | ∃ b, P b ∧ f ∈ S b}, fun K => ⟨fun hK => ⟨⟨hK.1, fun b hb => ((hS b K).1 (hK.2 b hb)).1⟩, ?_⟩,
    fun hK => ⟨hK.1.1, fun b hb => (hS b K).2 ⟨hK.1.2 b hb, fun f hf => hK.2 f ⟨b, hb, hf⟩⟩⟩⟩, ?_⟩
  · rintro f ⟨b, hb, hf⟩
    exact ((hS b K).1 (hK.2 b hb)).2 f hf
  · rintro ⟨⟨b, hb⟩, hT⟩
    obtain ⟨f, hf⟩ := hne b (hT b hb)
    exact ⟨f, b, hb, hf⟩
end GlobalTheory.UnfoldingCompare
