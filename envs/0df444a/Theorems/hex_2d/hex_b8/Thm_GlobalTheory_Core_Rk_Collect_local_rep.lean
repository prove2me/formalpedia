-- Prove2me | Theorems.hex_2d.hex_b8.Thm_GlobalTheory_Core_Rk_Collect_local_rep
-- name    : GlobalTheory.Core.Rk.Collect.local_rep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T00:25:32.16402+00:00
-- url     : https://prove2.me/theorems/2db8c7e2-d484-57f5-b3ac-f4e798b98735
-- title:
--   Collect: local rep
-- statement:
--   The Collect construction uses the local rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelExistsForContinuous.lean#L52-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelExistsForContinuous.lean#L52-L86

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_1c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DefiniteUnitaryQuotientCompactFundamentalDomainStatement
import Definitions.hex_07.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KFiniteTranslatesFiniteDimensionalStatement
import Definitions.hex_7a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLocalPlaceLocalModelsLinearSubspace
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_42.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelExistsForContinuous
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io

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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Collect
variable {D : D7}

theorem GlobalTheory.Core.Rk.Collect.local_rep {ψ : AddChar (AF D.host.F) ℂ} {A W : HSp D} {χS χT : (AE D)ˣ →* Circle} {omh : WRep (dblSp A) W}
    (hW : IsWeilDatumO ψ (dblSp A) W χS χT omh) {φ : WO (dblSp A) W → ℂ} (hφ : IsThetaFunO ψ (dblSp A) W φ)
    {K : Set (GA D A)}
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ
      {f : WO (dblSp A) W → ℂ | ∃ g₁ ∈ K, ∃ g₂ ∈ K, f = omh (io A (g₁, g₂), 1) φ})) :
    ∃ (n : ℕ) (b : Fin n → WO (dblSp A) W → ℂ) (c : Fin n → GA D A × GA D A → ℂ),
      (∀ j, IsThetaFunO ψ (dblSp A) W (b j)) ∧ (∀ j, ContinuousOn (c j) (K ×ˢ K)) ∧
      ∀ x ∈ K ×ˢ K, omh (io A x, 1) φ = ∑ j, c j x • b j := by sorry
