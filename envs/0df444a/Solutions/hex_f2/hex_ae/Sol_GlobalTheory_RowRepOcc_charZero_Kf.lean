-- Prove2me | solution 1 for GlobalTheory.RowRepOcc.charZero_Kf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:40:02.036061+00:00
-- url     : https://prove2.me/submissions/350c7198-3b7f-4439-95f9-6b7af4861f26

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_26.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParOfTwist
import Definitions.hex_79.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistInvOfCharLawsMultOne
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.RowRepOcc
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
include A
namespace GlobalTheory.RowRepOcc
theorem _root_.solution (i : N.Loc) : CharZero (Kf N i) :=
  (RingHom.charZero_iff (ϕ := A.iotaQ i) (A.iotaQ i).injective).2 inferInstance
end GlobalTheory.RowRepOcc
