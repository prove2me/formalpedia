-- Prove2me | Theorems.hex_22.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_analyticAt_sec_d86cbe5b3903
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_analyticAt_sec_d86cbe5b3903
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:22.732321+00:00
-- url     : https://prove2.me/theorems/227cf6dc-89a9-539a-af69-b7cee54a45cc
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts analytic At sec d86cbe5b3903: P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts analytic At sec d86cbe5b3903
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts analytic At sec d86cbe5b3903 construction uses the P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts analytic At sec d86cbe5b3903 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PAPrimeLeviCharts.lean#L111-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PAPrimeLeviCharts.lean#L111-L131

import Mathlib
import Definitions.hex_4d.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeLeviCharts
import Definitions.hex_cf.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StProjHoloLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_66.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PAPrimeLeviCharts
import Theorems.hex_90.hex_38.Thm_ReciprocityTheory_AnForm_continuousOn_levi
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm (levi levi_congr levi_comp levi_add_smul levi_re_analytic continuousOn_levi)
open GroundTheory.Heights₂.Heights.NineStatements.APrimeLeviCharts
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_analyticAt_sec_d86cbe5b3903 (M : CxModel P d) {e : OpenPartialHomeomorph M.Xc (Fin d → ℂ)}
    (he : ReciprocityTheory.AnForm.M.IsCompatChart M.atlas e) {U : Set M.Xc} (hU : IsOpen U)
    {s : M.Xc → (Σ k, ι k) → ℂ} (hs : ∀ p, M.atlas.HoloOn U fun y => s y p)
    {u : Fin d → ℂ} (hu : u ∈ e.target) (huU : e.symm u ∈ U) :
    AnalyticAt ℂ (fun u => s (e.symm u)) u := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«APrimeLeviCharts».«analyticAt_sec» := P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_analyticAt_sec_d86cbe5b3903
