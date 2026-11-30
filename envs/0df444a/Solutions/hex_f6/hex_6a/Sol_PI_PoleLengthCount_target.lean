-- Prove2me | solution 1 for PI.PoleLengthCount.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:11:41.070605+00:00
-- url     : https://prove2.me/submissions/422c8a30-77c3-4b95-bc44-80bfaaf555db

import Definitions.hex_33.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_GradedCoef
import Definitions.hex_43.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AALeAAp
import Theorems.hex_64.hex_44.Thm_PI_PoleLengthCount_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (hF : FiltStep) (hM : MonCount) (hS : Steps) : PI.LengthPoleInLift := by
  intro D B P j X ka wL wF G la Q S CRm T e c hOk hw hL
  obtain ⟨h1, h2, h3⟩ := hS G la Q S CRm T e c hOk hw hL
  exact bound hF hM G la Q T _ h1 h2 h3
end PI.PoleLengthCount
