-- Prove2me | Theorems.hex_19.hex_a0.Thm_UpperTheory_leafCurve_of_leafH0
-- name    : UpperTheory.leafCurve_of_leafH0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:04.460138+00:00
-- url     : https://prove2.me/theorems/19a0c0f0-b23c-5d49-9d76-376b3a7af520
-- title:
--   Upper Theory: leaf Curve of leaf H0
-- statement:
--   The Upper Theory construction uses the leaf Curve of leaf H0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LeafCurveOfLeafH0.lean#L83-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/LeafCurveOfLeafH0.lean#L83-L122

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Definitions.hex_7d.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPfEmpty
import Definitions.hex_8d.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_CurveMayerVietorisOfDegreeZero
import Definitions.hex_43.hex_35.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsDedekindDomainAffineSectionsOfIsCurve
import Definitions.hex_0d.hex_09.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_DedekindSpecOpenIsAffine
import Definitions.hex_71.hex_aa.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LeafCurveOfLeafH0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory.Cb.CurveInd

theorem UpperTheory.leafCurve_of_leafH0 :
    LateralTheory.E.E4.H0TwistOverClosedField → LateralTheory.E.E4.LeafCurve := by sorry
