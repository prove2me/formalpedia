-- Prove2me | Theorems.hex_36.hex_66.Thm_Formalism_L2_Col_fnOf_mul
-- name    : Formalism.L2.Col.fnOf_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:58:29.40363+00:00
-- url     : https://prove2.me/theorems/3666c409-be36-489b-934c-f740a80dc7de
-- title:
--   Col: fn Of mul
-- statement:
--   The Col construction uses the fn Of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L619-L626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L619-L626

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.fnOf_mul (G : ι → Matrix (Fin n) (Fin n) ℂ) (sh : ι → ℤ) (u M : ι → Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    fnOf G sh (fun τ => u τ * M τ) P = fnOf G sh M ((∏ τ, (u τ).det ^ sh τ) • blockAct ℂ u P) := by sorry
