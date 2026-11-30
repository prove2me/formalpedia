-- Prove2me | Theorems.hex_16.hex_88.Thm_PI_IwaMeasEx_PD_bd_mul
-- name    : PI.IwaMeasEx.PD.bd_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:43:51.712616+00:00
-- url     : https://prove2.me/theorems/16882f52-c9f9-5216-b15c-80602df075a7
-- title:
--   PD: bd mul
-- statement:
--   The PD construction uses the bd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/MemLeviGLOf.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/MemLeviGLOf.lean#L54-L74

import Definitions.hex_2e.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicFundamentalDomain
import Definitions.hex_ea.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MemLeviGLOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.PD
open Matrix Formalism.L2.S.S7.WittLeviSubgroups
variable {R : Type} [CommRing R] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
variable {e}
variable (lev : ι → ℕ)

theorem PI.IwaMeasEx.PD.bd_mul {T Ti : Matrix ι ι R} (hT : BLo lev T) (hTi : BLo lev Ti) (h : T * Ti = 1) :
    bd lev T * bd lev Ti = 1 := by sorry
