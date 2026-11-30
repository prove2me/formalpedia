-- Prove2me | Theorems.hex_41.hex_44.Thm_GlobalTheory_WeylDimBound_prod_ite_lt
-- name    : GlobalTheory.WeylDimBound.prod_ite_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:23:10.090625+00:00
-- url     : https://prove2.me/theorems/41445caf-1a85-5dcb-9f36-b7815e5d6560
-- title:
--   Weyl Dim Bound: prod ite lt
-- statement:
--   The Weyl Dim Bound construction uses the prod ite lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBound.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylDimFormulaDualityBound.lean#L48-L51

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_12.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.WeylDimBound

theorem GlobalTheory.WeylDimBound.prod_ite_lt (n : ℕ) (c : ℝ) :
    ∏ i : Fin n, ∏ j : Fin n, (if i < j then c else 1) = c ^ n.choose 2 := by sorry
