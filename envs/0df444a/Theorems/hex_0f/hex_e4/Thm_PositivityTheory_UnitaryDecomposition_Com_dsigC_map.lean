-- Prove2me | Theorems.hex_0f.hex_e4.Thm_PositivityTheory_UnitaryDecomposition_Com_dsigC_map
-- name    : PositivityTheory.UnitaryDecomposition.Com.dsigC_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:47:35.754172+00:00
-- url     : https://prove2.me/theorems/0fe49115-894c-5ad7-8bd7-c58c643233b9
-- title:
--   Com: dsig C map
-- statement:
--   The Com construction uses the dsig C map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L147-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L147-L157

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.Upq.Sm
variable {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1))
variable {e} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {P : H →L[ℂ] H'}

theorem PositivityTheory.UnitaryDecomposition.Com.dsigC_map (hF : Fits ε ε' e) (hP : Intertw ε' e π σ P) {η : H}
    (hd : ∀ X, inG ε X → DifferentiableAt ℝ (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • X)) η) 0)
    (Y : Matrix (Fin n) (Fin n) ℂ) : P (dsigC ε π (blk e (Y, 0)) η) = dsigC ε' σ Y (P η) := by sorry
