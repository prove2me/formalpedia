-- Prove2me | solution 3 for Cmp6.cA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:25:56.232973+00:00
-- url     : https://prove2.me/submissions/0a71e2a1-7377-41e3-99df-9aefd56538c0

import Mathlib
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_01.hex_d2.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_GammaEqDpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]
theorem solution (x : Reformulated.AutPerF.Acris l (OC l)) :
    cA l x = acrisNHom l (Reformulated.AutPerF.Acris.map l (e l).toRingHom x) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold acrisNHom; try unfold Reformulated.AutPerF.Acris.map; try unfold toRingHom; first | rfl | simp_all | ring | omega | grind | aesop)
