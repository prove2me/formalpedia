-- Prove2me | solution 1 for GlobalTheory.CoefModel.exists_coef_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:28:08.803377+00:00
-- url     : https://prove2.me/submissions/9be6b590-b34e-434c-b31c-ff8313e23236

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_76.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReframeVStdOfPosDef
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_48.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCoeffBlockAct
import Theorems.hex_f6.hex_74.Thm_GlobalTheory_CoefModel_exists_coef_round
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_05.hex_52.Thm_GlobalTheory_DefiniteQuotient_posDef_of_signature
import Theorems.hex_1b.hex_78.Thm_GlobalTheory_StdFrame_neg_eq_false_of_posDef


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix ComplexOrder
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CoefModel
variable {D : D7}
namespace GlobalTheory.CoefModel
theorem _root_.solution : ∀ (D : D7) (i : Fin D.R.m), (Vc D i).IsPosDef → ∃ (c : CoefA (Vc D i)) (c0 : VV D.what₂.LL (lamV D i) →ₛₗ[D.what₂.embLL] c.W), c.Is ∧ Bridge.CoefMapTie (Vc D i) c.coef c0 (rhoVr (labLL D) _) ∧ ∀ x y, inner ℂ (c0 x) (c0 y) = D.what₂.embLL (pairVr (labLL D) _ (if D.sp.Vneg ((i : ℕ) + 1) then -(Vc D i).gram else (Vc D i).gram) x y) := by
  intro D i h
  rw [GlobalTheory.StdFrame.neg_eq_false_of_posDef D i h, if_neg Bool.false_ne_true]
  refine exists_coef_round (Vc D i) (fun τ => ?_) _
  have := D.sp.V_sig ((i : ℕ) + 1) (tauE D τ)
  rw [h (tauE D τ)] at this
  exact GlobalTheory.DefiniteQuotient.posDef_of_signature this
end GlobalTheory.CoefModel
