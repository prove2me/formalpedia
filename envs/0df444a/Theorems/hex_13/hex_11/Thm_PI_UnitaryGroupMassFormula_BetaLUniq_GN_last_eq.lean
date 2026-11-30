-- Prove2me | Theorems.hex_13.hex_11.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_last_eq
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.GN.last_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T03:35:26.984665+00:00
-- url     : https://prove2.me/theorems/1311c858-3d2b-5b83-a5f0-45e8fe0b08a9
-- title:
--   GN: last eq
-- statement:
--   The GN construction uses the last eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/GramNondeg.lean#L22-L37

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.UnitaryGroupMassFormula.BetaLUniq.GN
variable {E : Type} [Field E] [StarRing E]

theorem PI.UnitaryGroupMassFormula.BetaLUniq.GN.last_eq {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (v : Fin (r + 1) → E) (x : E)
    (h : Z *ᵥ v = Pi.single (Fin.last r) x) :
    det Z * v (Fin.last r) = det (Z.submatrix Fin.castSucc Fin.castSucc) * x := by sorry
