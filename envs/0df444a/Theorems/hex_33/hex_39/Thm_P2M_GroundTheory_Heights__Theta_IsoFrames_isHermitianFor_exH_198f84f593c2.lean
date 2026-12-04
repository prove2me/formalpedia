-- Prove2me | Theorems.hex_33.hex_39.Thm_P2M_GroundTheory_Heights__Theta_IsoFrames_isHermitianFor_exH_198f84f593c2
-- name    : P2M_GroundTheory_Heights__Theta_IsoFrames_isHermitianFor_exH_198f84f593c2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:50:17.617573+00:00
-- url     : https://prove2.me/theorems/3339ab9a-872d-5e60-8f77-5189b3ec0d4d
-- title:
--   P2 M Ground Theory Heights  Theta Iso Frames is Hermitian For ex H 198f84f593c2: P2 M Ground Theory Heights  Theta Iso Frames is Hermitian For ex H 198f84f593c2
-- statement:
--   The P2 M Ground Theory Heights  Theta Iso Frames is Hermitian For ex H 198f84f593c2 construction uses the P2 M Ground Theory Heights  Theta Iso Frames is Hermitian For ex H 198f84f593c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/IsHermitianForExH.lean#L319-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/AdicFrames/IsHermitianForExH.lean#L319-L322

import Mathlib
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_cb.hex_da.Def_GroundTheory_AutomorphicForms_CompactFormulaUnitary
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_12.hex_33.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups_Lattice
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_7d.hex_0a.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_AdicFrames_IsHermitianForExH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.IsoFrames
open MeasureTheory Topology Filter Matrix TensorProduct NumberField IsDedekindDomain
  GroundTheory.Automorphic GroundTheory.Automorphic.RightCosetSpace
open scoped ENNReal NNReal NumberField.AdeleRing
noncomputable section

theorem P2M_GroundTheory_Heights__Theta_IsoFrames_isHermitianFor_exH_198f84f593c2 : IsHermitianFor (conjHom ℚ GaussQ) exH := by sorry

alias «GroundTheory».«Heights₂».«Theta».«IsoFrames».«isHermitianFor_exH» := P2M_GroundTheory_Heights__Theta_IsoFrames_isHermitianFor_exH_198f84f593c2
