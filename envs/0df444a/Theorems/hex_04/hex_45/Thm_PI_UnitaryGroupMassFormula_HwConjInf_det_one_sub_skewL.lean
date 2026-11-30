-- Prove2me | Theorems.hex_04.hex_45.Thm_PI_UnitaryGroupMassFormula_HwConjInf_det_one_sub_skewL
-- name    : PI.UnitaryGroupMassFormula.HwConjInf.det_one_sub_skewL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:04:17.550929+00:00
-- url     : https://prove2.me/theorems/044517a6-74af-5f31-976d-4d3694a2fccc
-- title:
--   Hw Conj Inf: det one sub skew L
-- statement:
--   The Hw Conj Inf construction uses the det one sub skew L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensityFirstBound.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HighestWeightConjugacy/DensityFirstBound.lean#L41-L45

import Definitions.hex_5f.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_CayMulConjTranspose
import Definitions.hex_6b.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensitySecondBound
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Matrix
open scoped ComplexOrder
open Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
variable [IsCMField L]

theorem PI.UnitaryGroupMassFormula.HwConjInf.det_one_sub_skewL (b : Matrix (Fin n) (Fin n) L) : (1 - skewL b).det ≠ 0 := by sorry
