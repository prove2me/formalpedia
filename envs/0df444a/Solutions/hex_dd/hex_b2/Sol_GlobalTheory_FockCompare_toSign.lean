-- Prove2me | solution 1 for GlobalTheory.FockCompare.toSign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:47:10.811795+00:00
-- url     : https://prove2.me/submissions/68e80c4b-eb1a-4d04-a9ab-1eb72ed00c6e

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_37.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijectiveStatement
import Definitions.hex_06.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealChartInfiniteAdelesCmTypeStatement
import Definitions.hex_45.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsArchimedeanAdeleChartOfRealChartStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDirectionalDerivFormulaAndSmoothStatement
import Definitions.hex_15.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CanonicalCommutationRelationsWeylNumberStatement
import Definitions.hex_9d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemOfIsKilledByOperatorProductsVacuumCreationStatement
import Definitions.hex_79.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKilledByOperatorProductsSuccCreationApplyStatement
import Definitions.hex_e7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompatStatement
import Definitions.hex_e2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanishStatement
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormulaStatement
import Definitions.hex_95.hex_da.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlaceStatement
import Definitions.hex_0a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRealPointUnitaryWithComponentsStatement
import Definitions.hex_09.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HermitianMajorantIsCartanInvolutionAndCommuteIffStatement
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePosStatement
import Definitions.hex_13.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComplexStructureOfInvolutionsPropertiesStatement
import Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctionsStatement
import Definitions.hex_5c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLinesStatement
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmoothStatement
import Definitions.hex_36.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeQuasiInvariantAndLevelStatement
import Definitions.hex_5e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroupStatement
import Definitions.hex_37.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SpanRealProjectionRationalPointsEqTopStatement
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_BddAboveOfSpanningPeriodsStatement
import Definitions.hex_23.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormThetaFunctionPeriodicRealVariablesStatement
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignInvolutionDiagonalIffStatement
import Definitions.hex_77.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FrameBasisMatrixOrthogonalPropertiesStatement
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JpqMulMonomialEqMulSignDiagonalStatement
import Definitions.hex_eb.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSignatureDecompositionDiagonalStatement
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedBasisOrthogonalStatement
import Definitions.hex_a2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHeisenbergDerivativeLinearOperatorsStatement
import Definitions.hex_43.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeisenbergDerivativeCommutatorRelationStatement
import Definitions.hex_1a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqZeroOfCreationEqZeroStatement
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Theorems.hex_43.hex_71.Thm_GlobalTheory_FockCompare_kfin_iff
import Theorems.hex_bd.hex_2b.Thm_GlobalTheory_FockCompare_rel_of_monomial
import Theorems.hex_08.hex_b5.Thm_GlobalTheory_T_frame_basis_matrix_orthogonal_properties
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_T_sign_involution_diagonal_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.FockCompare
theorem _root_.solution {Wl : WeilTied D X T} (K : Formalism.L2.Theta.KfinTied Wl) : ∃ b s, Matches K b s ∧ TieOn Wl s := by
  classical
  have hb : ∀ V : HSp D, ∃ b : Module.Basis (Fin V.rank) D.host.E V.V, V.SigOK → K.bas V = V.frame.toMatrix b := fun V => by
    by_cases hV : V.SigOK
    · obtain ⟨b, hb⟩ := (GlobalTheory.T.frame_basis_matrix_orthogonal_properties D V).1 _ (K.bas_unit V hV)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨V.frame, fun h => absurd h hV⟩
  choose b hb using hb
  let s : ∀ V : HSp D, InvFam V := fun V τ => (b V).constr D.host.E fun i =>
    if 0 < (tauE D τ (V.hT (b V i) (b V i))).re then b V i else -b V i
  have hs : ∀ V τ i, s V τ (b V i) = if 0 < (tauE D τ (V.hT (b V i) (b V i))).re then b V i else -b V i :=
    fun V τ i => (b V).constr_basis _ _ i
  have hM : Matches K b s := fun V hV => by
    have ho : ∀ i j, i ≠ j → V.hT (b V i) (b V j) = 0 := fun i j hij => by
      rw [← ((GlobalTheory.T.frame_basis_matrix_orthogonal_properties D V).2 (b V)).2.1 i j, ← hb V hV]
      exact K.bas_orth V hV i j hij
    have h1 := fun τ => (GlobalTheory.T.sign_involution_diagonal_iff D V (b V) ho τ (s V τ)).2 (hs V τ)
    refine ⟨hb V hV, ⟨ho, fun τ => (h1 τ).2⟩, fun τ => (h1 τ).1, fun τ =>
      rel_of_monomial hV τ (b V) ho (hs V τ) (K.cpt_gram V hV τ) ?_⟩
    rw [← hb V hV]
    exact K.cpt_bas V hV τ
  exact ⟨b, s, hM, (kfin_iff Wl K.cpt s fun V hV => (hM V hV).2.2.2).1 K.kfin⟩
end GlobalTheory.FockCompare
