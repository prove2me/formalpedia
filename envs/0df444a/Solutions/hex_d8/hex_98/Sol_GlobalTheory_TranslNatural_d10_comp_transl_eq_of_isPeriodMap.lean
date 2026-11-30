-- Prove2me | solution 1 for GlobalTheory.TranslNatural.d10_comp_transl_eq_of_isPeriodMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:24:41.857857+00:00
-- url     : https://prove2.me/submissions/05f7c44b-8a4a-4d1a-b5fd-0a2503d7afd9

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
import Theorems.hex_7a.hex_c8.Thm_GlobalTheory_TranslNatural_fderiv_comp_transl
import Theorems.hex_e7.hex_64.Thm_GlobalTheory_TranslNatural_fderiv_transl_smul
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
namespace GlobalTheory.TranslNatural
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P.1 ∈ B) (f : Pt E g → W) (v : Pt E g) :
    d10 (fun Q => f (transl τ x Q)) P v = d10 f (transl τ x P) (fderiv ℝ (transl τ x) P v) := by
  simp only [d10, fderiv_comp_transl hτ x hP f, ContinuousLinearMap.comp_apply,
    fderiv_transl_smul hτ x hP]
end GlobalTheory.TranslNatural
