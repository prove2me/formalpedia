-- Prove2me | Theorems.hex_3e.hex_79.Thm_GlobalTheory_CompanionTheory_ThTw_poisson_step
-- name    : GlobalTheory.CompanionTheory.ThTw.poisson_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T07:08:41.017949+00:00
-- url     : https://prove2.me/theorems/3e795c76-f00f-583a-8d48-2b598c13fa76
-- title:
--   Th Tw: poisson step
-- statement:
--   The Th Tw construction uses the poisson step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTwistIdentity.lean#L175-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTwistIdentity.lean#L175-L239

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.EisCovar PositivityTheory.GramSchwartzFunctions.EC
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTw
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}

theorem GlobalTheory.CompanionTheory.ThTw.poisson_step {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) {b₀ : HermE D ρ} (hb : b₀.1.det ≠ 0)
    {χ : (AE D)ˣ →* Circle} {θ : InfFam D} (hθ : IsInfFam θ) (m : Meas D ρ p) {Ω : G D p → Mx D ρ p → ℂ}
    (hΩ : IsTh ψ χ θ b₀ m.μ Ω) (g : G D p) (hg : mat g = blk4 0 1 (-1) 0) (h : G D p) (x y : Mx D ρ p) :
    ∑' ξ : Matrix (Fin ρ) (Fin p) D.host.E, ψ (Pp b₀ x (ξ.map (incA D))) * Ω h (ξ.map (incA D) + y) =
      ψ (-Pp b₀ x y) * ∑' ξ : Matrix (Fin ρ) (Fin p) D.host.E,
        ψ (Pp b₀ (-y) (ξ.map (incA D))) * Ω (g * h) (ξ.map (incA D) + x) := by sorry
