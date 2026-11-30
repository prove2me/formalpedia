-- Prove2me | Theorems.hex_3c.hex_28.Thm_GlobalTheory_CompanionTheory_SobComplete_ae_eq_of_tendsto
-- name    : GlobalTheory.CompanionTheory.SobComplete.ae_eq_of_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:17:08.361029+00:00
-- url     : https://prove2.me/theorems/3c287f3b-9bb2-566d-8490-0ad0bd260e95
-- title:
--   Sob Complete: ae eq of tendsto
-- statement:
--   The Sob Complete construction uses the ae eq of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpaceComplete.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SobolevSpaceComplete.lean#L21-L36

import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_df.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevOperatorFacts
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusJointCurve
import Definitions.hex_31.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLimitRightDerivativesStatement
import Definitions.hex_37.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SobolevSpaceComplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobComplete
variable {n : ℕ} [MeasurableSpace (G n)] {μ : Measure (G n)}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem GlobalTheory.CompanionTheory.SobComplete.ae_eq_of_tendsto {K : ℕ → Mat n → V} {L : Mat n → V} {y : Lp V 2 μ}
    (hK : ∀ k, MemLp (fun g : G n => K k g.val) 2 μ)
    (hy : Tendsto (fun k => cls μ (K k)) atTop (𝓝 y))
    (hp : ∀ g : G n, Tendsto (fun k => K k g.val) atTop (𝓝 (L g.val))) :
    y =ᵐ[μ] fun g : G n => L g.val := by sorry
