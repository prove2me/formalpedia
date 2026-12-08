-- Prove2me | Theorems.hex_13.hex_fb.Thm_ModularQMA_lemma_49
-- name    : ModularQMA.lemma_49
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:53.325246+00:00
-- url     : https://prove2.me/theorems/13fb549b-26ab-545f-897b-52d925aeecc6
-- title:
--   Lemma 49: compiled Pauli braiding gives approximate commutation/anticommutation of Z(a), X(b) (corrected: Magic Square parity check)
-- statement:
--   There is an absolute constant $C$ such that, for every blind delegation scheme satisfying Definition 38, polynomial-size public circuit for Alice, $n=\mathrm{poly}(\lambda)$, QPT prover as modeled in §6.4 and Alice question $q$: if the prover wins with probability $1-\varepsilon$ in the generalized KLVY compiled Pauli braiding test (Protocol 2), then $\mathbb E_{a,b\in\{0,1\}^n}\|Z(a)X(b)-(-1)^{a\cdot b}X(b)Z(a)\|^2_{\psi^q}\le C\varepsilon+\mathrm{negl}(\lambda)$ (Eq. (18)).
--
--   Differences from the source:
--   - correction: Protocol 4 (p. 45): the verifier checks only the agreement of Bob's value with Alice's u_k, "for the k ∈ [3] such that u_k = j"; "Π_{i:a_i=1} v_i" → the verifier also checks the Magic Square parity of Alice's three answers (XOR 0 on a row, 1 on a column), uses the k with i_k = j, and reads products of answer bits as XOR (±1 outcomes); reason: Protocol 4 is "a version of the Mermin-Peres Magic Square game", whose verifier checks the row/column constraint; without it, answering a fixed table of 9 bits wins with probability 1 while Bob's observables are ±1 multiples of the identity, so Lemma 50 fails (DISPROOF.md); u_k = j compares an answer bit with a cell index (typo)
--   - generalization: a prover in Protocol 7, i.e. Protocol 1 compiled with the [BK25] blind delegation from OSP and honest Alice's circuit → a QPT prover in the KLVY compilation of the test with any blind classical delegation scheme satisfying Definition 38 and any polynomial-size public circuit for Alice; reason: the proofs (via Lemma 47) use only the security of Definition 38; Protocol 7 is the special case
--   - reading: Definition 38 security "for any circuit Q, QPT adversary and two strings x₀, x₁" → for every polynomial-size circuit family Q_λ and string sequences x₀(λ), x₁(λ) of polynomial length; correctness uniformly over x and the reference system; reason: asymptotic reading of a circuit family; fixed Q, x₀, x₁ are constant sequences
--   - reading: O(ε) (and O(√ε), O(δ^{1/4})) in a bound with + negl(λ) → C·ε with one absolute constant C chosen before everything else in the statement; reason: the constants of [MNZ24] are absolute
--   - generalization: any Alice question q ∈ Q_A → any string of polynomial length; reason: the proof uses Definition 38 security, which holds for all inputs
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Lemma 49, p. 49

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Lemma 49** (p. 49). There is an absolute constant `C` such that: if a QPT prover as modeled
in §6.4 wins with probability `1 − ε` in the generalized KLVY compiled Pauli braiding test
(Protocol 2), then for any Alice question `q`,
`E_{a,b ∈ {0,1}^n} ‖Z(a)X(b) − (−1)^{a·b}X(b)Z(a)‖²_{ψ^q} ≤ C·ε + negl(λ)` (Eq. (18)). -/
theorem lemma_49 : ∃ C : ℝ, ∀ Pi : BDScheme, Pi.IsBlindDelegation →
    ∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
    ∀ n : ℕ → ℕ, PolyBound n → ∀ S : ℕ → Server, IsQPTServer S →
    ∀ x : ℕ → Str, PolyBound (fun lam => (x lam).length) →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        (avg fun ab : Basis (n lam) × Basis (n lam) =>
          brNorm (postAlice Pi lam (Q lam) (x lam) (S lam)) (fun j =>
            pureObs (S lam) j (n lam) true ab.1 * pureObs (S lam) j (n lam) false ab.2 -
              (if dotF2 ab.1 ab.2 then (-1 : ℂ) else 1) •
                (pureObs (S lam) j (n lam) false ab.2 * pureObs (S lam) j (n lam) true ab.1))) ≤
          C * (1 - compiledSucc Pi lam (Q lam) (braidTest (n lam)) (S lam)) + μ lam := by sorry

end ModularQMA
