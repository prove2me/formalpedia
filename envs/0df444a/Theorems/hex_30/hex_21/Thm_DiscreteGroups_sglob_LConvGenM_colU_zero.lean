-- Prove2me | Theorems.hex_30.hex_21.Thm_DiscreteGroups_sglob_LConvGenM_colU_zero
-- name    : DiscreteGroups.sglob.LConvGenM.colU_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:15:02.78402+00:00
-- url     : https://prove2.me/theorems/30219f2e-fd11-5d83-bbe7-7712389bf0a6
-- title:
--   LConv Gen M: col U zero
-- statement:
--   The LConv Gen M construction uses the col U zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ColUSingleOfGe.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ColUSingleOfGe.lean#L51-L55

import Definitions.hex_d0.hex_74.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
import Definitions.hex_4f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LongElementConjUnipotentRadical
import Definitions.hex_a9.hex_c0.Def_Development_DiscreteGroups_GlobalIrreducibility_ColUSingleOfGe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.Whittaker Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenM
variable {k : Type} [Field k] {n : ℕ}

theorem DiscreteGroups.sglob.LConvGenM.colU_zero (j : ℕ) : colU j (0 : Fin n → k) = 1 := by sorry
