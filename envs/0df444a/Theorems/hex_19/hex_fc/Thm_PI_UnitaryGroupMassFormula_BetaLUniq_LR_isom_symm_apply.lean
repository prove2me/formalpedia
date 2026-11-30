-- Prove2me | Theorems.hex_19.hex_fc.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_LR_isom_symm_apply
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.LR.isom_symm_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:31:06.367622+00:00
-- url     : https://prove2.me/theorems/19fcdf70-81a5-4ceb-99fe-7daad2ca18a5
-- title:
--   LR: isom symm apply
-- statement:
--   The LR construction uses the isom symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L107-L109

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.LR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.LR.isom_symm_apply {β : S.V ≃ₗ[E] S.V} (h : β ∈ Formalism.HermitianLatticesTheory.isom S.hT) (x y : S.V) :
    S.hT (β.symm x) (β.symm y) = S.hT x y := by sorry
