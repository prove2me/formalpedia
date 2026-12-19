-- Prove2me | Theorems.hex_27.hex_04.Thm_GlobalTheory_ResLoc_resTied_of_points
-- name    : GlobalTheory.ResLoc.resTied_of_points
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:53:52.821355+00:00
-- url     : https://prove2.me/theorems/2704c72b-65c6-5634-aa17-a6fc3506434b
-- title:
--   Res Loc: res Tied of points
-- statement:
--   The Res Loc construction uses the res Tied of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualCompatibleRows.lean#L175-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidualCompatibleRows.lean#L175-L215

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_bb.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolyEqOfIsRowPar
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChebSplitNd
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_35.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsXdAllIff
import Definitions.hex_6f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfIota
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairsOfTransport
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalParameterLawsOfWeilDeligneIdentification
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIrreducibleTwist
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceEq
import Definitions.hex_02.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TieAutAndSplit
import Definitions.hex_25.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairReadingOfJoinStatement
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_55.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyJoinOfAgreementStatement
import Definitions.hex_6f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm2OfPublishedInputsStatement
import Definitions.hex_35.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeStandardTwistStatement
import Definitions.hex_cf.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTiedRealizationPlaceStatement
import Definitions.hex_8e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceLocalIndexStatement
import Definitions.hex_fd.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedPlaceWeightPositiveStatement
import Definitions.hex_23.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualCompatibleRows
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d4.hex_bd.Thm_Formalism_HermitianLatticeCounting_Final_S8_residue
import Theorems.hex_cd.hex_80.Thm_GlobalTheory_EigTie_resTied_of_plSide
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_b1.hex_98.Thm_GlobalTheory_LocalData_resChar_prime
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_NRows_Inputs_hypO
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ResLoc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.EigTie (ResTied IsRowPar plRed resTied_of_plSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)

theorem GlobalTheory.ResLoc.resTied_of_points {D : D7} (hC : GlobalTheory.RowTie.ChebSplit D.nd) (Rw : RowSide D) (Pl : PlSide D) (hI : IotaOk D Pl)
    (hι : ∀ i : D.nd.Loc, D.naut.iotaQC i = qCast (D.nd.w_l i) (Pl.ι (D.nd.w i)))
    (hk : ∀ (i : D.nd.Loc) (y : D.nd.O i), ∃ h : iotaO D.nd D.naut i y ∈ Pl.plB (D.nd.w i),
      fbCast (D.nd.w_l i) (D.what₂.places.resChar_prime (D.nd.w i)) (D.nd.lPrime i).out
        (Pl.plκ (D.nd.w i) (IsLocalRing.residue (Pl.plB (D.nd.w i)) ⟨_, h⟩)) =
        D.naut.kFbar i (IsLocalRing.residue (D.nd.O i) y))
    (hW : ∀ i σ w, D.naut.locW i σ w = Rw.locR σ w) (hLaw : GlobalTheory.ThetaExh.ParamLaws D.nd D.naut) (hO : SumRepresentations.hypO D)
    (hXi : GlobalTheory.SplitRead.XiOverO D.nd D.naut) (hpair : ∀ i, GlobalTheory.RowTie.PairLift D.nd D.naut i)
    (hL : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ σ, D.what₂.isot j σ ≠ ⊥ → ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
      ∃ (i : D.nd.Loc) (P : D.naut.AV i) (x : D.nd.X i), D.nd.w i = w ∧ GlobalTheory.ThetaExh.Pairs D.nd D.naut i σ P ∧
        D.naut.ptV i P = some x) : ResTied D Rw := by sorry
