-- Prove2me | solution 1 for GlobalTheory.Amp.NormGram.mem_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:02:25.290309+00:00
-- url     : https://prove2.me/submissions/aabbb75d-4ebb-47b8-a49b-ed3e398c518f

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberNormalFormEqGramProjection
import Theorems.hex_a8.hex_ad.Thm_GlobalTheory_Amp_NormGram_iW_e
import Theorems.hex_4a.hex_fa.Thm_GlobalTheory_Amp_NormGram_middleSpaceEmbedding_apply_dualIsotropicIndex
import Theorems.hex_76.hex_33.Thm_GlobalTheory_Amp_NormGram_iW_w
import Theorems.hex_3e.hex_3d.Thm_GlobalTheory_Amp_NormGram_mem_Xsp
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_Amp_NormGram_mem_Hcom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormGram
variable {k r : ℕ}
variable {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r} {β : Fin r → ℕ}
namespace GlobalTheory.Amp.NormGram
theorem _root_.solution (hn : IsNormal k r β g) (hC : (Cm k r g).det ≠ 0) (v : Fin (2 * r + k + 1) → ℂ) :
    v ∈ Hcom k r z z' g ⊔ Xsp k r ↔ rS k r v = 0 ∧ herm (Hb k) (rW k r v) (rW k r z') = 0 ∧
      herm (Hb k) (rW k r v) (rW k r (g⁻¹ *ᵥ z)) = 0 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, x, hx, rfl⟩
    obtain ⟨-, h2, h3, h4⟩ := (mem_Hcom hn hC w).1 hw
    obtain ⟨h5, h6⟩ := mem_Xsp.1 hx
    have e1 : rW k r (w + x) = rW k r w + rW k r x := rfl
    have e2 : rS k r (w + x) = rS k r w + rS k r x := rfl
    rw [e1, e2, h2, h5, h6, add_zero, add_zero]
    exact ⟨rfl, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    have hW : ∀ w, rW k r (iW k r w) = w := fun w => funext (iW_w w)
    have hE : ∀ w, rE k r (iW k r w) = 0 := fun w => funext (iW_e w)
    have hS : ∀ w, rS k r (iW k r w) = 0 := fun w => funext (middleSpaceEmbedding_apply_dualIsotropicIndex w)
    refine ⟨iW k r (rW k r v), (mem_Hcom hn hC _).2 ⟨hE _, hS _, by rwa [hW], by rwa [hW]⟩,
      v - iW k r (rW k r v), mem_Xsp.2 ⟨?_, ?_⟩, by abel⟩
    · show rW k r v - rW k r (iW k r (rW k r v)) = 0
      rw [hW, sub_self]
    · show rS k r v - rS k r (iW k r (rW k r v)) = 0
      rw [hS, h1, sub_self]
end GlobalTheory.Amp.NormGram
