-- Prove2me | Theorems.hex_18.hex_00.Thm_GlobalTheory_StdLatSpan_toK_apply
-- name    : GlobalTheory.StdLatSpan.toK_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:11:18.925126+00:00
-- url     : https://prove2.me/theorems/18004cee-c915-5408-8c98-ab391ac74d2f
-- title:
--   Std Lat Span: to K apply
-- statement:
--   The Std Lat Span construction uses the to K apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StdWeylLatticesFgAndSpanCoeffSpace.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StdWeylLatticesFgAndSpanCoeffSpace.lean#L13-L13

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_f2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StdWeylLatticesFgAndSpanCoeffSpace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.StdLatSpan
variable (K : Type) [Field K] [NumberField K]

theorem GlobalTheory.StdLatSpan.toK_apply {σ : Type} (f : MvPolynomial σ (𝓞 K)) : toK K σ f = map (algebraMap (𝓞 K) K) f := by sorry
