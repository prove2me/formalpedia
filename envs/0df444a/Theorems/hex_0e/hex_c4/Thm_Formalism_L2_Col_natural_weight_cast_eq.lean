-- Prove2me | Theorems.hex_0e.hex_c4.Thm_Formalism_L2_Col_natural_weight_cast_eq
-- name    : Formalism.L2.Col.natural_weight_cast_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:34:33.006223+00:00
-- url     : https://prove2.me/theorems/0ec47831-04f2-5d6c-a806-47524e467b3f
-- title:
--   Col: natural weight cast eq
-- statement:
--   The Col construction uses the natural weight cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FactorialSumLePowMulProd.lean#L58-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FactorialSumLePowMulProd.lean#L58-L66

import Mathlib
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_81.hex_52.Def_Formalism_LocalToGlobal_Columns_BzdConjTTranspose
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_61.hex_fc.Def_Formalism_LocalToGlobal_Columns_FactorialSumLePowMulProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.HermitianLattices.TraceIntegrality

theorem Formalism.L2.Col.natural_weight_cast_eq {κ : ℕ} (lam : DomWeight (κ + 1)) (i : Fin (κ + 1)) :
    ((lam.natW i : ℕ) : ℤ) = plus (castW rfl lam) i := by sorry
