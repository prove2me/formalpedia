-- Prove2me | Theorems.hex_35.hex_59.Thm_P2M_GlobalTheory_TorsionForm_FlatAcyc_fderiv_comp_snd_apply__04b1a561fc7e
-- name    : P2M_GlobalTheory_TorsionForm_FlatAcyc_fderiv_comp_snd_apply__04b1a561fc7e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:43:41.757475+00:00
-- url     : https://prove2.me/theorems/35591366-875e-4e6b-9e07-a498f752ca7a
-- title:
--   P2 M Global Theory Torsion Form Flat Acyc fderiv comp snd apply  04b1a561fc7e: P2 M Global Theory Torsion Form Flat Acyc fderiv comp snd apply  04b1a561fc7e
-- statement:
--   The P2 M Global Theory Torsion Form Flat Acyc fderiv comp snd apply  04b1a561fc7e construction uses the P2 M Global Theory Torsion Form Flat Acyc fderiv comp snd apply  04b1a561fc7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointFibreOperator.lean#L14-L20

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]

theorem P2M_GlobalTheory_TorsionForm_FlatAcyc_fderiv_comp_snd_apply__04b1a561fc7e {F : (Fin g → ℂ) → W} {b : E} {z : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F z) (v : Pt E g) :
    fderiv ℝ (fun P : Pt E g => F P.2) (b, z) v = fderiv ℝ F z v.2 := by sorry

alias «GlobalTheory».«TorsionForm».«FlatAcyc».«fderiv_comp_snd_apply'» := P2M_GlobalTheory_TorsionForm_FlatAcyc_fderiv_comp_snd_apply__04b1a561fc7e
