-- Prove2me | solution 1 for GlobalTheory.UnfoldingCompare.IsChoice.value_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:16.4669+00:00
-- url     : https://prove2.me/submissions/e2575986-aa95-4e36-9c19-63dc8499739e

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_34.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeTensorUnfolding
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
namespace IsChoice
theorem _root_.solution {X : Type} {T : ((X → ℝ≥0∞) → Prop) → Prop} (hT : IsChoice T)
    (p : X → Prop) (x₀ : X) (h₀ : p x₀) (L : X → ℝ≥0∞) {m : ℝ≥0∞} (hm : m ≠ 0) (hm' : m ≠ ⊤) :
    T (fun f => ∀ x, p x → L x = m * f x) ↔
      ∀ x, p x → ∃ I, T (fun f => f x = I) ∧ L x = m * I := by
  obtain ⟨S, hS, hne⟩ := hT
  constructor
  · intro h x hx
    obtain ⟨h1, h2⟩ := (hS _).1 h
    obtain ⟨f₀, hf₀⟩ := hne h1
    refine ⟨f₀ x, (hS _).2 ⟨h1, fun f hf => ?_⟩, h2 f₀ hf₀ x hx⟩
    exact (ENNReal.mul_right_inj hm hm').1 ((h2 f hf x hx).symm.trans (h2 f₀ hf₀ x hx))
  · intro h
    obtain ⟨I₀, hI₀, -⟩ := h x₀ h₀
    refine (hS _).2 ⟨((hS _).1 hI₀).1, fun f hf x hx => ?_⟩
    obtain ⟨I, hI, hL⟩ := h x hx
    rw [hL, ((hS _).1 hI).2 f hf]
end IsChoice
end GlobalTheory.UnfoldingCompare
