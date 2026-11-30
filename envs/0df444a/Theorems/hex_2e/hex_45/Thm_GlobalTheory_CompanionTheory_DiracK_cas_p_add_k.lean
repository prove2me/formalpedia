-- Prove2me | Theorems.hex_2e.hex_45.Thm_GlobalTheory_CompanionTheory_DiracK_cas_p_add_k
-- name    : GlobalTheory.CompanionTheory.DiracK.cas_p_add_k
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:47.905409+00:00
-- url     : https://prove2.me/theorems/2e450d3c-6bad-5a71-a181-757d6eec5e76
-- title:
--   Dirac K: cas p add k
-- statement:
--   The Dirac K construction uses the cas p add k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L521-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CliffordHighestWeightVector.lean#L521-L529

import Mathlib
import Definitions.hex_08.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LftMulRgt
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiracK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ} {R : Type} [Ring R]

theorem GlobalTheory.CompanionTheory.DiracK.cas_p_add_k (E1 E2 : Fin n → Fin n → R) :
    (∑ a, ∑ b, (E1 a b - E2 a b) * (E1 b a - E2 b a)) + Formalism.REAL.Cas (fun a b => E1 a b + E2 a b) =
      2 * Formalism.REAL.Cas E1 + 2 * Formalism.REAL.Cas E2 := by sorry
