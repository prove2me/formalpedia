-- Prove2me | Theorems.hex_1a.hex_79.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_isometry_toLp
-- name    : PositivityTheory.TfC.CuspProjectionOrthogonality.isometry_toLp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T01:43:24.02152+00:00
-- url     : https://prove2.me/theorems/1a79dd82-fc26-5b4e-a990-439a9e80cdab
-- title:
--   Cusp Projection Orthogonality: isometry to Lp
-- statement:
--   The Cusp Projection Orthogonality construction uses the isometry to Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/CuspProjectionOrthogonality.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CuspidalAdmissibility/CuspProjectionOrthogonality.lean#L38-L40

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.CuspProjectionOrthogonality
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.TfC.CuspProjectionOrthogonality.isometry_toLp (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] :
    Isometry (toLp μ) := by sorry
