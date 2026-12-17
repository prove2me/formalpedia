-- Prove2me | Theorems.hex_0d.hex_12.Thm_GlobalTheory_KSOpen_derivMap_apply
-- name    : GlobalTheory.KSOpen.derivMap_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:57.91593+00:00
-- url     : https://prove2.me/theorems/0d12cc7d-4f27-54b7-9a4a-546fe7b84efa
-- title:
--   KSOpen: deriv Map apply
-- statement:
--   The KSOpen construction uses the deriv Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerAffineOpenAbelianPullback.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKodairaSpencerAffineOpenAbelianPullback.lean#L172-L174

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_90.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineHomOfField
import Definitions.hex_e9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechKodairaSpencerClassAbelianTripleStatement
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldImageOpenImmersion
import Definitions.hex_8b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPullbackLineBundleTransitionEqAppLE
import Definitions.hex_0b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianTripleMapIsOpenImmersionOpensRange
import Definitions.hex_06.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionEqBasePoint
import Definitions.hex_f6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisMovesAlongSemiAbelianTripleMap
import Definitions.hex_b1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentTranslateLiftsSemiAbelianTripleMap
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKodairaSpencerAffineOpenAbelianPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSOpen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.KSOpen.derivMap_apply {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) (D : Derivation ℤ A A) (r : A) :
    derivMap ψ D (ψ r) = ψ (D r) := by sorry
