-- Prove2me | solution 2 for PI.Dv.Tr.phiS_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:04:15.104371+00:00
-- url     : https://prove2.me/submissions/1c19c1d0-82aa-49d1-8cb9-dad4e092f6bd

import Mathlib
import Definitions.hex_77.hex_1a.Def_Formalism_PeriodIntegrals_SameFormAllLevels
import Definitions.hex_ba.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_ESMulESOfNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open PI.Dv
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
theorem solution (T : GoodSet K G) (s : T.S) : phiS T s 1 = eS T s := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
