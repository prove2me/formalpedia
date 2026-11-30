-- Prove2me | Theorems.hex_30.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_formDiff_ee3d5a7228d1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_formDiff_ee3d5a7228d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:17:20.875102+00:00
-- url     : https://prove2.me/theorems/30b03eb7-0dfc-5143-a668-739b76529c06
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Psh form Diff ee3d5a7228d1: P2 M Ground Theory Heights  Heights Analytic Limit is Psh form Diff ee3d5a7228d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Psh form Diff ee3d5a7228d1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Psh form Diff ee3d5a7228d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassStepB.lean#L27-L39

import Mathlib
import Definitions.hex_f3.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UIObjects
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_80.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassStepB
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_a3.hex_3c.Thm_ReciprocityTheory_AnForm_levi_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_zero continuousOn_levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh isPotential_ofFun)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell)
noncomputable section
variable {e : ℕ} {W : Type} [TopologicalSpace W] {A : FinHolAtlas e W}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_formDiff_ee3d5a7228d1 {Om th : LocPot W} (hO : IsPotential A Om) (hth : IsPotential A th)
    (hle : LeviLe A Set.univ 1 th 1 Om) : IsPsh A (formDiff Om th) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isPsh_formDiff» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_formDiff_ee3d5a7228d1
