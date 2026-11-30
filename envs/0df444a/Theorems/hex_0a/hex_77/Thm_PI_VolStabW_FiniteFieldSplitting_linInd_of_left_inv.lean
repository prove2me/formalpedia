-- Prove2me | Theorems.hex_0a.hex_77.Thm_PI_VolStabW_FiniteFieldSplitting_linInd_of_left_inv
-- name    : PI.VolStabW.FiniteFieldSplitting.linInd_of_left_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:37:20.30891+00:00
-- url     : https://prove2.me/theorems/0a77510f-bbb5-426e-98c1-0a72d4fab6ed
-- title:
--   Finite Field Splitting: lin Ind of left inv
-- statement:
--   The Finite Field Splitting construction uses the lin Ind of left inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/LocDensFFS.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/LocDensFFS.lean#L44-L49

import Mathlib
import Definitions.hex_89.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFF
import Definitions.hex_cd.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensFFS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW
open PI.VolStabW.FiniteFieldSplitting
open Matrix
variable {k : Type} [Field k] [Finite k]

theorem PI.VolStabW.FiniteFieldSplitting.linInd_of_left_inv {M a : ℕ} (W : Matrix (Fin a) (Fin M) k) (P : Matrix (Fin M) (Fin a) k)
    (h : W * P = 1) : LinearIndependent k (cols P) := by sorry
