-- Prove2me | Theorems.hex_01.hex_2e.Thm_GlobalTheory_Shares_PolyDict_sp_finrank
-- name    : GlobalTheory.Shares.PolyDict.sp_finrank
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:21:12.45662+00:00
-- url     : https://prove2.me/theorems/012e5144-ffa4-5267-a389-8f6007c3fe14
-- title:
--   Poly Dict: sp finrank
-- statement:
--   The Poly Dict construction uses the sp finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/GenericSectionsPolynomialDictionary.lean#L151-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/GenericSectionsPolynomialDictionary.lean#L151-L170

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_4c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.PolyDict
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j}

theorem GlobalTheory.Shares.PolyDict.sp_finrank (R : Rdg X) (u : WeightFamilies.Wt D j) (M : Submodule B.KO (B.Cusp j u)) :
    FiniteDimensional ℂ (R.sp u M) ∧ Module.finrank ℂ (R.sp u M) = Module.finrank B.KO M := by sorry
