-- Prove2me | Theorems.hex_0b.hex_cc.Thm_GlobalTheory_T_clifford_vector_spin_weight
-- name    : GlobalTheory.T.clifford_vector_spin_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:40.307222+00:00
-- url     : https://prove2.me/theorems/0bcc432e-64e4-568e-bbcd-41ab9fc44a5c
-- title:
--   T: clifford vector spin weight
-- statement:
--   The T construction uses the clifford vector spin weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordVectorSpinWeightStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordVectorSpinWeightStatement.lean#L9-L12

import Mathlib
import Definitions.hex_dd.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeight
import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_cf.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordVectorSpinWeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.clifford_vector_spin_weight : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (c : Fin n → Fin n → Matrix ι ι ℂ), IsCliff c →
    ∀ q : ι → ℂ, (∀ a b, a < b → c b a *ᵥ q = 0) →
    (∀ a, spinM c a a *ᵥ q = ((-(rhoV n a) : ℝ) : ℂ) • q) ∧ ∀ a b, a < b → spinM c b a *ᵥ q = 0 := by sorry
