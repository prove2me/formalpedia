-- Prove2me | Theorems.hex_03.hex_d6.Thm_GlobalTheory_BranchFormula_prod_split
-- name    : GlobalTheory.BranchFormula.prod_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:53.783865+00:00
-- url     : https://prove2.me/theorems/03d60998-3dde-5e3b-a856-89cc79c948b3
-- title:
--   Branch Formula: prod split
-- statement:
--   The Branch Formula construction uses the prod split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SplitLastBlockActX.lean#L23-L26

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br

theorem GlobalTheory.BranchFormula.prod_split {M : Type*} [CommMonoid M] {N n : ℕ} (hN : N = n + 1) (f : Fin N → M) :
    ∏ a, f a = (∏ a : Fin n, f (iC hN a)) * f (iL hN) := by sorry
