-- Prove2me | Theorems.hex_24.hex_d5.Thm_GlobalTheory_T_localBasisLattice_index_coprime
-- name    : GlobalTheory.T.localBasisLattice_index_coprime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:43:04.158958+00:00
-- url     : https://prove2.me/theorems/24d5b665-d75f-5a17-87ec-908dd772dac9
-- title:
--   T: local Basis Lattice index coprime
-- statement:
--   The T construction uses the local Basis Lattice index coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalBasisLatticeIndexCoprimeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalBasisLatticeIndexCoprimeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalBasisLatticeIndexCoprime
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_18.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalBasisLatticeIndexCoprimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localBasisLattice_index_coprime : ∀ (D : D7), admG1 D → ∀ (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (N N' r : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (p : ℕ), p.Prime → (La D (tor0 D cc δ) L L').FG → LocBasis D p (YYl D L L') b → Nat.Coprime (((LaB D (tor0 D cc δ) b).addSubgroupOf (La D (tor0 D cc δ) L L')).index) p := by sorry
