-- Prove2me | Theorems.hex_06.hex_5b.Thm_GlobalTheory_CoefScale_weight_colW_apply
-- name    : GlobalTheory.CoefScale.weight_colW_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:07:14.033742+00:00
-- url     : https://prove2.me/theorems/065b66dc-041c-5d7a-b1c6-ab2e9666896d
-- title:
--   Coef Scale: weight col W apply
-- statement:
--   The Coef Scale construction uses the weight col W apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockActionDiagonalCoefficientSpaceSmul.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockActionDiagonalCoefficientSpaceSmul.lean#L13-L23

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_46.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockActionDiagonalCoefficientSpaceSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CoefScale

theorem GlobalTheory.CoefScale.weight_colW_apply {r n : ℕ} (m : Fin r × Fin n →₀ ℕ) (t : Fin n) :
    Finsupp.weight (Formalism.GradedWeylDivisibility.colW r n) m t = ∑ a : Fin r, m (a, t) := by sorry
