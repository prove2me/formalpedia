-- Prove2me | Theorems.hex_35.hex_5a.Thm_ModularQMA_theorem_52
-- name    : ModularQMA.theorem_52
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:13.523564+00:00
-- url     : https://prove2.me/theorems/355a592b-8a92-59c1-8803-fd3e12b78c59
-- title:
--   Theorem 52: compiled braiding and mixed-versus-pure tests force Pauli observables up to an isometry (corrected: Magic Square parity check)
-- statement:
--   There is an absolute constant $C$ such that, for every blind delegation scheme satisfying Definition 38, polynomial-size public circuit for Alice, polynomial-size X/Z Hamiltonian family (giving $n$ and $D$) and QPT prover: if the prover wins with probability $1-\varepsilon$ in both the compiled Protocol 2 and the compiled Protocol 5, then there are $H'=\mathbb C^{2^n}\otimes H_{aux}$ and isometries $V:H\to H'$ such that for every Alice question $q$, $\mathbb E_{w\sim D}\mathbb E_{a\in\{0,1\}^n}\|O^w(a)-V^\dagger(\sigma_w(a)\otimes1_{aux})V\|^2_{\psi^q}\le C\sqrt\varepsilon+\mathrm{negl}(\lambda)$.
--
--   Differences from the source:
--   - correction: Protocol 4 (p. 45): the verifier checks only the agreement of Bob's value with Alice's u_k, "for the k ∈ [3] such that u_k = j"; "Π_{i:a_i=1} v_i" → the verifier also checks the Magic Square parity of Alice's three answers (XOR 0 on a row, 1 on a column), uses the k with i_k = j, and reads products of answer bits as XOR (±1 outcomes); reason: Protocol 4 is "a version of the Mermin-Peres Magic Square game", whose verifier checks the row/column constraint; without it, answering a fixed table of 9 bits wins with probability 1 while Bob's observables are ±1 multiples of the identity, so Lemma 50 fails (DISPROOF.md); u_k = j compares an answer bit with a cell index (typo)
--   - generalization: a prover in Protocol 7, i.e. Protocol 1 compiled with the [BK25] blind delegation from OSP and honest Alice's circuit → a QPT prover in the KLVY compilation of the test with any blind classical delegation scheme satisfying Definition 38 and any polynomial-size public circuit for Alice; reason: the proofs (via Lemma 47) use only the security of Definition 38; Protocol 7 is the special case
--   - generalization: the X/Z Hamiltonian of Protocol 1 produced by Lemma 37 for the instance → any family of X/Z Hamiltonians H = 1 − E_{w∼D} Σ_{u∈Q(w)} π^w_u of polynomial size; reason: the statements concern only the form of H; the instance's Hamiltonian is a special case
--   - reading: Definition 38 security "for any circuit Q, QPT adversary and two strings x₀, x₁" → for every polynomial-size circuit family Q_λ and string sequences x₀(λ), x₁(λ) of polynomial length; correctness uniformly over x and the reference system; reason: asymptotic reading of a circuit family; fixed Q, x₀, x₁ are constant sequences
--   - reading: O(ε) (and O(√ε), O(δ^{1/4})) in a bound with + negl(λ) → C·ε with one absolute constant C chosen before everything else in the statement; reason: the constants of [MNZ24] are absolute
--   - reading: wins with probability 1 − ε in both protocols → ε(λ) = max(0, 1 − success in Protocol 2, 1 − success in Protocol 5); reason: one ε for both
--   - reading: H_aux an arbitrary polynomial-size auxiliary register; V an isometry; every Alice question q → some aux(λ) and isometries V_λ chosen before the questions; for every question sequence of polynomial length a negligible term; reason: V does not depend on q; the negligible term may depend on q
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Theorem 52, p. 50

import Mathlib
import Definitions.hex_cb.hex_1b.Def_ModularQMA_KLVY

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Theorem 52** (p. 50). There is an absolute constant `C` such that: if a QPT prover wins with
probability `1 − ε` in both the compiled Protocol 2 and the compiled Protocol 5 (for the
distribution `D`), then there are a Hilbert space `H' = ℂ^{2^n} ⊗ H_aux` and an isometry
`V : H → H'` such that for every Alice question `q`,
`E_{w∼D} E_{a ∈ {0,1}^n} ‖O^w(a) − V†(σ_w(a) ⊗ 1_aux)V‖²_{ψ^q} ≤ C·√ε + negl(λ)`. -/
theorem theorem_52 : ∃ C : ℝ, ∀ Pi : BDScheme, Pi.IsBlindDelegation →
    ∀ Q : ℕ → QCirc, PolyBound (fun lam => (Q lam).size) →
    ∀ h : ℕ → XZHam, PolyBound (fun lam => (h lam).n + (h lam).dCoins) →
    ∀ S : ℕ → Server, IsQPTServer S →
      ∃ (aux : ℕ → ℕ) (V : (lam : ℕ) → Matrix (Basis ((h lam).n + aux lam)) (Basis (S lam).nP) ℂ),
        (∀ lam, IsIsometry (V lam)) ∧
        ∀ q : ℕ → Str, PolyBound (fun lam => (q lam).length) →
          ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
            let ε := max 0 (max (1 - compiledSucc Pi lam (Q lam) (braidTest (h lam).n) (S lam))
              (1 - compiledSucc Pi lam (Q lam) (mixedPureTest (h lam)) (S lam)))
            (avg fun r : Basis (h lam).dCoins => avg fun a : Basis (h lam).n =>
              brNorm (postAlice Pi lam (Q lam) (q lam) (S lam)) (fun j =>
                mixedObs (S lam) j (h lam).n ((h lam).dMap r) a -
                  (V lam)ᴴ * tensorId (aux lam) (sigmaW ((h lam).dMap r) a) * V lam)) ≤
              C * Real.sqrt ε + μ lam := by sorry

end ModularQMA
