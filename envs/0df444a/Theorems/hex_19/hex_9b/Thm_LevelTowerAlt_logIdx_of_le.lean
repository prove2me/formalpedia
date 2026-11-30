-- Prove2me | Theorems.hex_19.hex_9b.Thm_LevelTowerAlt_logIdx_of_le
-- name    : LevelTowerAlt.logIdx_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:17.288281+00:00
-- url     : https://prove2.me/theorems/199bea8b-0dea-5ad6-a29a-023769c7519c
-- title:
--   Level Tower Alt: log Idx of le
-- statement:
--   The Level Tower Alt construction uses the log Idx of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L178-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsSmulMemEig.lean#L178-L184

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Definitions.hex_a4.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherFurther
import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {L V : Type} [Field L] [NumberField L] [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]

theorem LevelTowerAlt.logIdx_of_le {n : ℕ} {b : Fin n → V} (hb : LinearIndependent L b) {X Y : Submodule (𝓞 L) V} (hYX : Y ≤ X)
    (h1 : Sub X (Submodule.span (𝓞 L) (Set.range b))) (h2 : Sub (Submodule.span (𝓞 L) (Set.range b)) Y) :
    logIdx X b = logIdx Y b + Real.log (Y.toAddSubgroup.relIndex X.toAddSubgroup : ℕ) := by sorry
