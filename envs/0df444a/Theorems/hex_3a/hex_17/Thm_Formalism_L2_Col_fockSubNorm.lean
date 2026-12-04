-- Prove2me | Theorems.hex_3a.hex_17.Thm_Formalism_L2_Col_fockSubNorm
-- name    : Formalism.L2.Col.fockSubNorm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:55:36.342671+00:00
-- url     : https://prove2.me/theorems/3a171041-23ec-51bf-b21b-8235b0763f57
-- title:
--   Col: fock Sub Norm
-- statement:
--   The Col construction uses the fock Sub Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L249-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FockNormSubstitutionBound.lean#L249-L249

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.fockSubNorm : FockSubNorm := by sorry
