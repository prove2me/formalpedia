-- Prove2me | Theorems.hex_33.hex_07.Thm_GlobalTheory_KS_AdjDlog_sq_g
-- name    : GlobalTheory.KS.AdjDlog.sq_g
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:20:11.324487+00:00
-- url     : https://prove2.me/theorems/3307b320-dd99-4d9b-aebd-cf2a65f18d97
-- title:
--   Adj Dlog: sq g
-- statement:
--   The Adj Dlog construction uses the sq g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L74-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CohomologyLogDerivativeAdjointEndomorphisms.lean#L74-L99

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {X Y Z : Scheme.{0}}

theorem GlobalTheory.KS.AdjDlog.sq_g (L : LB X) (ψ : Sq → (Z ⟶ X)) (J J' : Sq → L.ι) {O : Z.Opens}
    (h : O ≤ LB.wchart L ψ J ⊓ LB.wchart L ψ J') :
    (res h ((LB.LinComb L ψ sqε).g J J')).val * pbT (ψ ⟨{0}⟩) (L.g (J ⟨{0}⟩) (J' ⟨{0}⟩)).val O *
      pbT (ψ ⟨{1}⟩) (L.g (J ⟨{1}⟩) (J' ⟨{1}⟩)).val O =
      pbT (ψ ⟨∅⟩) (L.g (J ⟨∅⟩) (J' ⟨∅⟩)).val O * pbT (ψ ⟨{0, 1}⟩) (L.g (J ⟨{0, 1}⟩) (J' ⟨{0, 1}⟩)).val O := by sorry
