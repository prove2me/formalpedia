-- Prove2me | Theorems.hex_2c.hex_dc.Thm_P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_eq_2aaa9983ef87
-- name    : P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_eq_2aaa9983ef87
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:56.966309+00:00
-- url     : https://prove2.me/theorems/2cdcd644-0281-57f1-8f84-80ed5b50dcd6
-- title:
--   P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char eq 2aaa9983ef87: P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char eq 2aaa9983ef87
-- statement:
--   The P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char eq 2aaa9983ef87 construction uses the P2 M Ground Theory Heights  Theta Wm Sys Equiv gl Char eq 2aaa9983ef87 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L221-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/SchroedingerTranslates/WmSysEquivDet.lean#L221-L251

import Mathlib
import Definitions.hex_f5.hex_37.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_WmSysObjects
import Definitions.hex_99.hex_fa.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_ExistsInverseFontaineElementMemFilNegOne
import Definitions.hex_9b.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_LocallyCompactField_Countability
import Definitions.hex_b2.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_SchroedingerTranslates_WmSysEquivDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.WmSysEquiv
open MeasureTheory Measure Topology Filter Set
open scoped NNReal ENNReal Pointwise
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [SigmaCompactSpace F]

theorem P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_eq_2aaa9983ef87 (g : GL ι F) : glChar g = distribHaarChar F (Matrix.GeneralLinearGroup.det g) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«WmSysEquiv».«glChar_eq» := P2M_GroundTheory_Heights__Theta_WmSysEquiv_glChar_eq_2aaa9983ef87
