-- Prove2me | Theorems.hex_0e.hex_ed.Thm_GlobalTheory_Core_Rk_FockBox_dRho_delta
-- name    : GlobalTheory.Core.Rk.FockBox.dRho_delta
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:34:55.297647+00:00
-- url     : https://prove2.me/theorems/0eed483e-6ec5-5fc5-8d4a-8c0e6df8dc74
-- title:
--   Fock Box: d Rho delta
-- statement:
--   The Fock Box construction uses the d Rho delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingSeesawTensorMapPolynomialFockVector.lean#L158-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingSeesawTensorMapPolynomialFockVector.lean#L158-L174

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardCharStatement
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_84.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSeesawTensorMapPolynomialFockVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FockBox
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (resL resR)
open GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ}
variable {A B : HSp D}

theorem GlobalTheory.Core.Rk.FockBox.dRho_delta (hθ : IsInfFam θ) (hψ : IsStdChar D ψ (-1)) (τ : D.what₂.Tau)
    (z : Matrix (Fin B.rank) (Fin (dblSp A).rank) ℂ) {f₁ f₂ : WO A B → ℂ} (h₁ : IsThetaFunO ψ A B f₁)
    (h₂ : IsThetaFunO ψ A B f₂) :
    dRho (heisO ψ (dblSp A) B) θ τ z (delta A B f₁ f₂) =
      delta A B (dRho (heisO ψ A B) θ τ (z.submatrix id (colL A)) f₁) f₂ +
        delta A B f₁ (dRho (heisO ψ A B) θ τ (-z.submatrix id (colR A)) f₂) := by sorry
