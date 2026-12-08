-- Prove2me | solution 2 for PI.VolStabS.continuous_sgl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:25.829231+00:00
-- url     : https://prove2.me/submissions/4b4d92dc-580c-4de9-acdf-a62fd52822fa

import Mathlib
import Definitions.hex_15.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensSAChar
import Definitions.hex_af.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensChLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Complex
open PI PI.VolStabS
open Classical
theorem solution {F : Type} [Field F] (v : InfinitePlace F) : Continuous (sgl v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sgl; first | fun_prop | continuity | measurability | simp_all | aesop)
