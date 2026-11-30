-- Prove2me | Theorems.hex_34.hex_e0.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_betaF_rhoA
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.betaF_rhoA
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:42.556696+00:00
-- url     : https://prove2.me/theorems/34e050c4-5df9-5d18-9b08-6422ea0eef77
-- title:
--   Rg Key Transfer: beta F rho A
-- statement:
--   The Rg Key Transfer construction uses the beta F rho A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L156-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L156-L169

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.betaF_rhoA (T : KType ε Λ) (μ : Fin n → ℤ) (m : ℕ) (κ : KG ε) (a : AS T m)
    (y : Matrix (Fin n) (Fin n) ℂ) :
    betaF T μ (rhoA T m κ a) y = ∑ x : Wd n m, inner ℂ T.w (T.op κ (a x)) *
      ∑ w' : Fin x.1 → Fin n × Fin n, (∏ i, adC (toMK κ) (x.2 i) (w' i)) * lw (List.ofFn w') (PhiO μ) y := by sorry
