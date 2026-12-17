-- Prove2me | solution 1 for GlobalTheory.FlatModel.charZero_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:42:07.855564+00:00
-- url     : https://prove2.me/submissions/b59be460-7163-4b4a-9aa1-558ae0042011

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTangentPresentationPrime
import Definitions.hex_41.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitTorsOfGenericLevelStatement
import Definitions.hex_7c.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelLocallyNoetherianStatement
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointLiftToFieldStatement
import Definitions.hex_22.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedPointExtensionStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisFrameMapStatement
import Definitions.hex_64.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLocalOfKernelAtPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
open GlobalTheory.FlatModel
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete
open GlobalTheory GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (F : IntermediateField ℚ ℂ)
    (f : Sp (FractionRing R) ⟶ Sp F) : CharZero R := by
  letI : Algebra F (FractionRing R) := (Spec.preimage f).hom.toAlgebra
  haveI : CharZero (FractionRing R) := charZero_of_injective_algebraMap (algebraMap F (FractionRing R)).injective
  exact (algebraMap R (FractionRing R)).charZero_iff (IsFractionRing.injective R (FractionRing R)) |>.2 inferInstance
end GlobalTheory.FlatModel
