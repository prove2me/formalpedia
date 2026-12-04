-- Prove2me | Theorems.hex_2b.hex_bd.Thm_Formalism_L2_DIV_RecNums_ofNum_hX
-- name    : Formalism.L2.DIV.RecNums.ofNum_hX
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:48.537309+00:00
-- url     : https://prove2.me/theorems/2bbdfe1b-8761-5875-a333-ff8e59474b21
-- title:
--   Rec Nums: of Num h X
-- statement:
--   The Rec Nums construction uses the of Num h X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L675-L678
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/NumbersLink.lean#L675-L678

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open Formalism.L2.DIV.RecNums
variable (N : NumDatum) {J : Type} [Fintype J] (eJ : J ≃ Fin N.R.m) (δ : Code N) (T : ℕ)
  (Nc lam0 C0 ce Ch Sw C1 : ℝ) (H : N.NumFacts δ Nc lam0 C0 ce Ch Sw C1)

theorem Formalism.L2.DIV.RecNums.ofNum_hX (j : J) : (ofNum N eJ δ T Nc lam0 C0 ce Ch Sw C1 H).hX j = N.hX Ch ((eJ j).1 + 1) := by sorry
