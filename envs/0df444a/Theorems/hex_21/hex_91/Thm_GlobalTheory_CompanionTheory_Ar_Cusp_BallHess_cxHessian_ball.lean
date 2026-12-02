-- Prove2me | Theorems.hex_21.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallHess_cxHessian_ball
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.cxHessian_ball
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:09:01.64465+00:00
-- url     : https://prove2.me/theorems/21916f45-4ca3-5912-852b-79b883bc3284
-- title:
--   Ball Hess: cx Hessian ball
-- statement:
--   The Ball Hess construction uses the cx Hessian ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L337-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereDensityOfBallPotential.lean#L337-L359

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_f2.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ComplexHessianTransposeIsHermitian
import Definitions.hex_84.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotential
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.BallHess
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.BallHess.cxHessian_ball [DecidableEq Ψ] (q : Ψ × Fin j × Fin j' ≃ Fin n) (t : Fin n → ℂ) (ht : t ∈ ballDom q) :
    cxHessian (fun t' => ballPot q t' / 2) t = (1 / 2 : ℂ) • Matrix.of fun x y : Fin n =>
      if (q.symm x).1 = (q.symm y).1 then
      ((1 - ballMat q t (q.symm x).1 * (ballMat q t (q.symm x).1)ᴴ)⁻¹ : Matrix (Fin j) (Fin j) ℂ) (q.symm y).2.1 (q.symm x).2.1 *
       ((1 - (ballMat q t (q.symm x).1)ᴴ * ballMat q t (q.symm x).1)⁻¹ : Matrix (Fin j') (Fin j') ℂ) (q.symm x).2.2 (q.symm y).2.2 else 0 := by sorry
