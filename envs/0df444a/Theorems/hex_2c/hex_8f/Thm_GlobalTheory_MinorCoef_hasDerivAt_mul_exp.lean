-- Prove2me | Theorems.hex_2c.hex_8f.Thm_GlobalTheory_MinorCoef_hasDerivAt_mul_exp
-- name    : GlobalTheory.MinorCoef.hasDerivAt_mul_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:07:47.866526+00:00
-- url     : https://prove2.me/theorems/2c8f8e5c-ca31-5582-931f-6453e81be2c8
-- title:
--   Minor Coef: has Deriv At mul exp
-- statement:
--   The Minor Coef construction uses the has Deriv At mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L159-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProdForm.lean#L159-L169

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
variable {P Q R S : ℕ}

theorem GlobalTheory.MinorCoef.hasDerivAt_mul_exp (Z : Matrix (Ix P Q) (Ix R S) ℂ) (Y : Mat R S) (t : ℂ) (i : Ix P Q) (a : Ix R S) :
    HasDerivAt (fun s : ℂ => (Z * NormedSpace.exp (s • Y)) i a) ((Z * NormedSpace.exp (t • Y) * Y) i a) t := by sorry
