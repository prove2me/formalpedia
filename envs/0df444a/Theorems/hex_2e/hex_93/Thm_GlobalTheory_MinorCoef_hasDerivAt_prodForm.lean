-- Prove2me | Theorems.hex_2e.hex_93.Thm_GlobalTheory_MinorCoef_hasDerivAt_prodForm
-- name    : GlobalTheory.MinorCoef.hasDerivAt_prodForm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:12:33.581487+00:00
-- url     : https://prove2.me/theorems/2e93bb7a-62cf-5472-9653-7a5d5792ef9b
-- title:
--   Minor Coef: has Deriv At prod Form
-- statement:
--   The Minor Coef construction uses the has Deriv At prod Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L20-L37

import Mathlib
import Definitions.hex_90.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerOfCoef
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Definitions.hex_c2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorIrreducibleModules
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_40.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProdForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.RealLift
open GlobalTheory GlobalTheory.MinorCoef
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.MinorCoef.hasDerivAt_prodForm (L : ι → Module.End ℂ V) (e : ι → ℂ → V →ₗ[ℂ] ℂ)
    (h : ∀ w t f, HasDerivAt (fun s => e w s f) (e w t (L w f)) t) (t : ℂ) (T : ⨂[ℂ] _ : ι, V) :
    HasDerivAt (fun s => GlobalTheory.TensIrr.prodForm (V := fun _ : ι => V) (fun w => e w s) T)
      (GlobalTheory.TensIrr.prodForm (V := fun _ : ι => V) (fun w => e w t) (sumPl (V := fun _ : ι => V) L T)) t := by sorry
