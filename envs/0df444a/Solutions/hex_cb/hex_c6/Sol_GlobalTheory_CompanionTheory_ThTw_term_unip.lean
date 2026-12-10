-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThTw.term_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T04:47:37.865547+00:00
-- url     : https://prove2.me/submissions/e8ebcf1f-fa97-42b4-81e8-d1297d19446c

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_f4.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCovariance
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantWeylInvolution
import Definitions.hex_f1.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHalfTr
import Definitions.hex_10.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockMatrixInjective
import Definitions.hex_ac.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTwistIdentity
import Theorems.hex_22.hex_e6.Thm_GlobalTheory_CompanionTheory_ThTw_quad_shift_pr
import Theorems.hex_ea.hex_ea.Thm_GlobalTheory_CompanionTheory_ThTw_character_phase_identity
import Theorems.hex_14.hex_a9.Thm_GlobalTheory_CompanionTheory_ThTw_trA_pr_sub
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
namespace GlobalTheory.CompanionTheory.ThTw
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {b₀ : HermE D ρ}
    {χ : (AE D)ˣ →* Circle} {θ : InfFam D} {μ : Measure (Mx D ρ p)} {Ω : G D p → Mx D ρ p → ℂ}
    (hΩ : IsTh ψ χ θ b₀ μ Ω) (g : G D p) {b : Mx D p p} (hb : adj b = b)
    (hg : mat g = blk4 1 b 0 1) (h : G D p) (x y X : Mx D ρ p)
    (hq : ψ (halfTr (Matrix.trace (b ⬝ pr b₀ X X))) = 1) :
    ψ (trA (Matrix.trace (pr b₀ (x - y ⬝ b) X))) * Ω (g * h) (X + y) =
      ψ (halfTr (Matrix.trace (pr b₀ y (y ⬝ b)))) * (ψ (trA (Matrix.trace (pr b₀ x X))) * Ω h (X + y)) := by
  rw [hΩ.unip g b hg h, quad_shift_pr b₀ hb, trA_pr_sub, ← mul_assoc, character_phase_identity ψ _ _ _ _ hq, mul_assoc]
end GlobalTheory.CompanionTheory.ThTw
