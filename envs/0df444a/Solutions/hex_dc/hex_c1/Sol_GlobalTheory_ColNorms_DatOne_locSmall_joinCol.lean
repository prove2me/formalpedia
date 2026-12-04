-- Prove2me | solution 1 for GlobalTheory.ColNorms.DatOne.locSmall_joinCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:10:47.105598+00:00
-- url     : https://prove2.me/submissions/d4a0a36e-c38c-4f36-819d-5f44aa216eb6

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_98.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftFrLifts
import Definitions.hex_a3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecond
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSeventh
import Theorems.hex_61.hex_99.Thm_GlobalTheory_ColNorms_DatOne_proj_mem
import Theorems.hex_20.hex_1a.Thm_GlobalTheory_ColNorms_DatOne_inX_mem_iff
import Theorems.hex_b0.hex_e4.Thm_GlobalTheory_ColNorms_DatOne_joinCol_inX
import Theorems.hex_46.hex_9f.Thm_GlobalTheory_ColNorms_DatOne_joinCol_add
import Theorems.hex_59.hex_36.Thm_GlobalTheory_LastSteps_joinCol_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.DatOne
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K]
namespace GlobalTheory.ColNorms.DatOne
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {q n' c' n c : ℕ} {ex' ex : ℕ → ℕ} {Φ : HomE E (n' + c') (n + c) → K} {β : ℝ}
    (h : LocSmall q (LocE.lamY P q n' c' ex') (LocE.lamY P q n c ex) Φ β) (y' : Sp E n) :
    LocSmall q (stdAt E n' P) (stdAt E n P) (fun x₀ => Φ (joinCol x₀ y')) β := by
  refine ⟨fun x hx y hy => ?_, fun x z hz => ?_, fun σ x => h.2.2 σ _⟩
  · have := h.1 _ hx _ ((inX_mem_iff P q n' c' ex' y).2 hy)
    rw [joinCol_inX] at this
    exact (inX_mem_iff P q n c ex _).1 this
  · show Φ (joinCol (x + (q : E) • z) y') = Φ (joinCol x y')
    rw [joinCol_add]
    exact h.2.1 _ _ fun v hv => (inX_mem_iff P q n c ex _).2 (hz _ (proj_mem hv))
end GlobalTheory.ColNorms.DatOne
