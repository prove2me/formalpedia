-- Prove2me | Theorems.hex_2e.hex_5a.Thm_GlobalTheory_GaussSubst_gaussAbs_prod_le_one
-- name    : GlobalTheory.GaussSubst.gaussAbs_prod_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:52:35.355643+00:00
-- url     : https://prove2.me/theorems/2e5aaef1-202c-5485-81fc-7dbd729f34b6
-- title:
--   Gauss Subst: gauss Abs prod le one
-- statement:
--   The Gauss Subst construction uses the gauss Abs prod le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussAbsProdLeOne.lean#L44-L54

import Mathlib
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_f2.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussAbsProdLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField MvPolynomial
open GlobalTheory GlobalTheory.GaussSubst
variable {E : Type} [Field E] [NumberField E] (v : FinitePlace E)

theorem GlobalTheory.GaussSubst.gaussAbs_prod_le_one {τ ι : Type} (t : Finset ι) (F : ι → MvPolynomial τ E)
    (hF : ∀ i ∈ t, ReciprocityTheory.MultiplicativeHeights.gaussAbs v (F i) ≤ 1) :
    ReciprocityTheory.MultiplicativeHeights.gaussAbs v (∏ i ∈ t, F i) ≤ 1 := by sorry
