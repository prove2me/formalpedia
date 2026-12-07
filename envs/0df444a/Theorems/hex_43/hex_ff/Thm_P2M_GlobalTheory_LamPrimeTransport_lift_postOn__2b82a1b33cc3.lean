-- Prove2me | Theorems.hex_43.hex_ff.Thm_P2M_GlobalTheory_LamPrimeTransport_lift_postOn__2b82a1b33cc3
-- name    : P2M_GlobalTheory_LamPrimeTransport_lift_postOn__2b82a1b33cc3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:11:35.615484+00:00
-- url     : https://prove2.me/theorems/43ffb000-06d7-5b6b-b022-c0ecde16ccb4
-- title:
--   P2 M Global Theory Lam Prime Transport lift post On  2b82a1b33cc3: P2 M Global Theory Lam Prime Transport lift post On  2b82a1b33cc3
-- statement:
--   The P2 M Global Theory Lam Prime Transport lift post On  2b82a1b33cc3 construction uses the P2 M Global Theory Lam Prime Transport lift post On  2b82a1b33cc3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LambdaPrimeEqLambdaThree.lean#L147-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LambdaPrimeEqLambdaThree.lean#L147-L153

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_54.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestriction
import Definitions.hex_6e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLiftFormsFiniteGroupAction
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterConjugate
import Definitions.hex_4f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateLiftLinearIsometry
import Definitions.hex_ab.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThGEquiv
import Definitions.hex_03.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GWEqChiSmul
import Definitions.hex_a6.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExtVMemLevSubVOfLift
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPToLiftReal
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_30.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LambdaPrimeEqLambdaThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.LiftRows
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.LamPrimeTransport
open Formalism.IndefR.RecTie
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem P2M_GlobalTheory_LamPrimeTransport_lift_postOn__2b82a1b33cc3 {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (L : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)) (X : MMap M) :
    PiTensorProduct.lift (postOn M L X) = L ∘ₗ PiTensorProduct.lift X := by sorry

alias «GlobalTheory».«LamPrimeTransport».«lift_postOn'» := P2M_GlobalTheory_LamPrimeTransport_lift_postOn__2b82a1b33cc3
