-- Prove2me | Theorems.hex_07.hex_27.Thm_LevelTowerAlt_span_I_le
-- name    : LevelTowerAlt.span_I_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:02:17.288497+00:00
-- url     : https://prove2.me/theorems/0727ade6-8cbd-5182-938c-1d44a956bc54
-- title:
--   Level Tower Alt: span I le
-- statement:
--   The Level Tower Alt construction uses the span I le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L59-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/LinearIndependentImg.lean#L59-L59

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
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
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)

theorem LevelTowerAlt.span_I_le : Submodule.span (𝓞 L) (A.I : Set V) ≤ A.Λ := by sorry
