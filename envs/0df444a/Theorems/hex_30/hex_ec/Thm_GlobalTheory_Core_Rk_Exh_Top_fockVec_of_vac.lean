-- Prove2me | Theorems.hex_30.hex_ec.Thm_GlobalTheory_Core_Rk_Exh_Top_fockVec_of_vac
-- name    : GlobalTheory.Core.Rk.Exh.Top.fockVec_of_vac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:26:05.636253+00:00
-- url     : https://prove2.me/theorems/30ecb0c7-1790-5223-96ff-8875d91cae00
-- title:
--   Top: fock Vec of vac
-- statement:
--   The Top construction uses the fock Vec of vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EulerFactorFromDoubling.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EulerFactorFromDoubling.lean#L41-L46

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_fc.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RegularisedThetaPairingIdentityStatement
import Definitions.hex_2b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoxProductsOrthogonalSumTargetCartanFockStatement
import Definitions.hex_f8.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingIntegralsVanishOfAllLiftsVanishStatement
import Definitions.hex_1e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPlacesIntegralNonzeroConstantStatement
import Definitions.hex_32.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ZetaResidueNeZeroOfSimplePoleLiftLFunctionStatement
import Definitions.hex_b1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingWittTowerReductionStatement
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsVacuumVectorPrincipalCongruenceSupportStatement
import Definitions.hex_04.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSumHyperbolicPlanesOrthogonalWittDecomposiStatement
import Definitions.hex_dd.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteRealGroupFixesSplitSpaceWeilVacuumStatement
import Definitions.hex_1c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteUnitaryQuotientCompactFundamentalDomainStatement
import Definitions.hex_26.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoeffAtNegOneZetaOfEisCoeffAt
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_f8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumHermitianSpaceDoubled
import Definitions.hex_a0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardChar
import Definitions.hex_c1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingVectorFockPairIsCompactFinite
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_5d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EulerFactorFromDoubling
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Exh GlobalTheory.Core.Rk.Exh.Top
variable {D : D7}

theorem GlobalTheory.Core.Rk.Exh.Top.fockVec_of_vac {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {A H : HSp D} {sA : RealMat A} {sH : RealMat H}
    {f : WO A H → ℂ} (hf : IsThetaFunO ψ A H f)
    (hv : ∀ τ, IsFockVacAt (heisO ψ A H) θ τ (cplxO (sA τ) (sH τ)) f) : IsFockVec ψ θ A H sA sH f := by sorry
