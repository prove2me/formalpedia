-- Prove2me | Theorems.hex_0b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_isOpen_blocks_e4d05f3478bc
-- name    : P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_isOpen_blocks_e4d05f3478bc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:06:22.519632+00:00
-- url     : https://prove2.me/theorems/0b0b9fe0-c929-5b09-94dd-5bca400a65d1
-- title:
--   P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts is Open blocks e4d05f3478bc: P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts is Open blocks e4d05f3478bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts is Open blocks e4d05f3478bc construction uses the P2 M Ground Theory Heights  Heights Nine Statements APrime Levi Charts is Open blocks e4d05f3478bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PAPrimeLeviCharts.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/PAPrimeLeviCharts.lean#L20-L25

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_isOpen_blocks_e4d05f3478bc : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NineStatements».«APrimeLeviCharts».«isOpen_blocks» := P2M_GroundTheory_Heights__Heights_NineStatements_APrimeLeviCharts_isOpen_blocks_e4d05f3478bc
