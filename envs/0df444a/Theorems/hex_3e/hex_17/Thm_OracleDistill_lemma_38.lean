-- Prove2me | Theorems.hex_3e.hex_17.Thm_OracleDistill_lemma_38
-- name    : OracleDistill.lemma_38
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:32.979362+00:00
-- url     : https://prove2.me/theorems/3e17faa1-5376-579c-80bf-84d7a00dd3bd
-- title:
--   Lemma 38 — ϵ-distilling two oracles forces nearly orthogonal pair-test final states
-- statement:
--   (Successful distillation forces distinguishability; arXiv:2609.31596v1, Lemma 38, p. 83). Suppose an OD protocol uses `T_OD` queries to distill each of two different Boolean oracles `O_f` and `O_g` into an `ϵ`-approximate version of itself, `0 ≤ ϵ < 1`. Then, for any initial state `|x₀⟩|+⟩^{⊗m}` with `f(x₀) ≠ g(x₀)`, the pair test between `O_f` and `O_g` ends with nearly orthogonal final states, `|⟨ψ^{T_OD+1}_{f|(f,g)}|ψ^{T_OD+1}_{g|(f,g)}⟩| ≤ √(2ϵ − ϵ²)` (F16). (The protocol is written with its ancilla purified to `|A⟩`, Eq. (F15).)
--
--   Differences from the source:
--   - encoding: an OD protocol with purified ancilla |A⟩; ψ^{T_OD+1} → PureODProtocol with stateAfter … T (the state after all T queries and U_T); reason: Eq. (F15); index shift t ↦ t − 1
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 38, p. 83

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 38** (Successful distillation forces distinguishability; arXiv:2609.31596v1, Lemma 38,
p. 83). Suppose an OD protocol uses `T_OD` queries to distill each of two different Boolean oracles
`O_f` and `O_g` into an `ϵ`-approximate version of itself, `0 ≤ ϵ < 1`. Then, for any initial state
`|x₀⟩|+⟩^{⊗m}` with `f(x₀) ≠ g(x₀)`, the pair test between `O_f` and `O_g` ends with nearly orthogonal
final states, `|⟨ψ^{T_OD+1}_{f|(f,g)}|ψ^{T_OD+1}_{g|(f,g)}⟩| ≤ √(2ϵ − ϵ²)` (F16).
(The protocol is written with its ancilla purified to `|A⟩`, Eq. (F15).) -/
theorem lemma_38 {n m T : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (Q : PureODProtocol (Bits n × Bits m) A T) (f g : Bits n → Bits m) (hfg : f ≠ g) (ϵ : ℝ)
    (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ < 1) (hf : dnorm (Q.run (boolOracle f) - boolOracle f) ≤ ϵ)
    (hg : dnorm (Q.run (boolOracle g) - boolOracle g) ≤ ϵ) (x0 : Bits n) (hx0 : f x0 ≠ g x0) :
    ‖ip (Q.stateAfter (boolOracleU f) (pairInput x0) T)
        (Q.stateAfter (boolOracleU g) (pairInput x0) T)‖ ≤ Real.sqrt (2 * ϵ - ϵ ^ 2) := by sorry

end OracleDistill
