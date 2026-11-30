-- Prove2me | solution 1 for GlobalTheory.CuspCompare.isIsot_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:04:33.002543+00:00
-- url     : https://prove2.me/submissions/bc1e8480-1f2c-4d4a-98d1-a6bf51359bff

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_bb.hex_03.Thm_GlobalTheory_CuspCompare_perp_iff
import Theorems.hex_c9.hex_08.Thm_GlobalTheory_CuspCompare_forall_mulVec_eq_zero
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
open Formalism.MainNotions.S Formalism.UG NumberField
open scoped TensorProduct
namespace GlobalTheory.CuspCompare
theorem _root_.solution (I : AutInst) (W : Submodule I.E (Fin I.n → I.E)) :
    I.IsIsot W ↔ ∃ (r : ℕ) (C : Matrix (Fin I.n) (Fin r) I.E), (0 < r ∧ LinearIndependent I.E Cᵀ ∧
      cT (starRingEnd I.E) C * I.J * C = 0) ∧ Submodule.span I.E (Set.range C.col) = W := by
  have key : ∀ (r : ℕ) (C : Matrix (Fin I.n) (Fin r) I.E),
      (∀ x ∈ Submodule.span I.E (Set.range C.col), ∀ y ∈ Submodule.span I.E (Set.range C.col),
        hform (starRingEnd I.E) I.J x y = 0) ↔ cT (starRingEnd I.E) C * I.J * C = 0 := fun r C => by
    rw [← Matrix.range_mulVecLin, ← forall_mulVec_eq_zero]
    constructor
    · intro h a
      rw [← mulVec_mulVec, ← perp_iff]
      rintro _ ⟨b, rfl⟩
      exact h _ ⟨b, rfl⟩ _ ⟨a, rfl⟩
    · rintro h _ ⟨b, rfl⟩ _ ⟨a, rfl⟩
      exact (perp_iff _ _ C _).2 ((mulVec_mulVec _ _ _).trans (h a)) _ ⟨b, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    let b := Module.finBasis I.E W
    let C : Matrix (Fin I.n) (Fin (Module.finrank I.E W)) I.E := fun i k => (b k).1 i
    have e : Submodule.span I.E (Set.range C.col) = W := by
      have : Set.range C.col = W.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
    refine ⟨_, C, ⟨Nat.pos_of_ne_zero fun h => h1 (Submodule.finrank_eq_zero.1 h),
      b.linearIndependent.map' W.subtype W.ker_subtype, (key _ C).1 (by rw [e]; exact h2)⟩, e⟩
  · rintro ⟨r, C, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨fun h => ?_, (key r C).2 h3⟩
    exact h2.ne_zero ⟨0, h1⟩ (Submodule.span_eq_bot.1 h _ ⟨⟨0, h1⟩, rfl⟩)
end GlobalTheory.CuspCompare
