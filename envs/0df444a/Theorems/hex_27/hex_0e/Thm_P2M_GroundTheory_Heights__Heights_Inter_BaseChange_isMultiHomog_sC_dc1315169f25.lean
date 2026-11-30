-- Prove2me | Theorems.hex_27.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomog_sC_dc1315169f25
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomog_sC_dc1315169f25
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:29:27.574869+00:00
-- url     : https://prove2.me/theorems/270e149e-5e5d-40dd-b3e9-ca3c303a1398
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog s C dc1315169f25: P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog s C dc1315169f25
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog s C dc1315169f25 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change is Multi Homog s C dc1315169f25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L73-L79

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomog_sC_dc1315169f25 {s : MRing ι ℚ} {a : K → ℕ} (hs : NumbersDVR.IsMultiHomog s a) :
    NumbersDVR.IsMultiHomog (sC s) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«isMultiHomog_sC» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_isMultiHomog_sC_dc1315169f25
