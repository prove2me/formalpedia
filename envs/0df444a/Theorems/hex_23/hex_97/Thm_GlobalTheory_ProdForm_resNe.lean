-- Prove2me | Theorems.hex_23.hex_97.Thm_GlobalTheory_ProdForm_resNe
-- name    : GlobalTheory.ProdForm.resNe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:36:28.383516+00:00
-- url     : https://prove2.me/theorems/23975ee6-4059-5f7e-a684-ffdfb25ba543
-- title:
--   Prod Form: res Ne
-- statement:
--   The Prod Form construction uses the res Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantFactorsProd.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResultantFactorsProd.lean#L22-L24

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharFinprodLocKMulInfEqOneStatement
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMInfinityComponentGlobalUnitStatement
import Definitions.hex_e0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdFormulaSqrtNormalizedAbsValuesCMFieldStatement
import Definitions.hex_ef.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMSplitPlaceMulConjPlaceEqOneStatement
import Definitions.hex_11.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfConjugatePlaceEqStatement
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOrEqOfUnderMaximalRealSubfieldEqCMFieldStatement
import Definitions.hex_5f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMLocKNonsplitEqNegOnePowStatement
import Definitions.hex_6f.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjResultantOfEllPolysStatement
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfMulAndAbsHalfNegOneStatement
import Definitions.hex_23.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodEqFinprodMemFibresOfSectionStatement
import Definitions.hex_d8.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResultantFactorsProd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.ProdForm

theorem GlobalTheory.ProdForm.resNe : ∀ (K : Type) [Field K] (P Q : K[X]), P.Monic → Q.Monic → IsCoprime P Q → resultant P Q ≠ 0 := by sorry
