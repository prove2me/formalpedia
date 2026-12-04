-- Prove2me | Theorems.hex_48.hex_6e.Thm_GlobalTheory_T_sharp_epsilon_root_idempotent_sum
-- name    : GlobalTheory.T.sharp_epsilon_root_idempotent_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:01.61448+00:00
-- url     : https://prove2.me/theorems/486e5aae-cb09-5bd2-816f-8389b7bbe9de
-- title:
--   T: sharp epsilon root idempotent sum
-- statement:
--   The T construction uses the sharp epsilon root idempotent sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSumStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SharpEpsilonRootIdempotentSumStatement.lean#L7-L12

import Mathlib
import Definitions.hex_da.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSum
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sharp_epsilon_root_idempotent_sum : ∀ {l : ℕ} [Fact l.Prime] (ε : Eps l) (ρ : ℕ → ((base l).cont ℤ_[l]).A),
  (∀ (m : ℕ) (z : ℤ_[l]), Hom.f ((base l).evCont z) (ρ 0) - (base l).s (ε.e 0) ^ (PadicInt.toZModPow m z).val ∈ Ideal.span {(base l).pi ^ (l ^ m)}) →
  (∀ m, ρ (m + 1) ^ l = ρ m) → ∀ m, ((base l).cont ℤ_[l]).sharp (ρ m) =
    ∑ c : ZMod (l ^ m), ((base l).cont ℤ_[l]).sharp (GlobalTheory.CompanionTheory.ContUniv.ind (base l) m c) *
      ((base l).cont ℤ_[l]).sharp (((base l).cont ℤ_[l]).s (ε.e m)) ^ c.val := by sorry
