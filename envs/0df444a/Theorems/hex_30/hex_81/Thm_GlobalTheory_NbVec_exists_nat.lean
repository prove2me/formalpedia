-- Prove2me | Theorems.hex_30.hex_81.Thm_GlobalTheory_NbVec_exists_nat
-- name    : GlobalTheory.NbVec.exists_nat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:55:44.430963+00:00
-- url     : https://prove2.me/theorems/30810f6f-45c4-5829-a543-3bc725641f85
-- title:
--   Nb Vec: exists nat
-- statement:
--   The Nb Vec construction uses the exists nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L82-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTransvectionVectorsNeighbour.lean#L82-L121

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneIntegerConjDiffPrimeTo
import Definitions.hex_1e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTransvectionVectorsNeighbour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.NbVec
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.NbVec.exists_nat {q : ℕ} (hq : q.Prime) (μ : K)
    (h : ∀ Q : Ideal (𝓞 K), Q.IsPrime → (q : 𝓞 K) ∈ Q → ∃ p a : 𝓞 K, a ∉ Q ∧ (a : K) = (p : K) * μ) :
    ∃ m : ℕ, Nat.Coprime m q ∧ ∃ r : 𝓞 K, (m : K) = (r : K) * μ := by sorry
