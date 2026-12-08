-- Prove2me | Theorems.hex_2b.hex_9a.Thm_ModularQMA_claim_22
-- name    : ModularQMA.claim_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:06.076996+00:00
-- url     : https://prove2.me/theorems/2b9af112-44e0-55bf-a0ba-8e228fdc9909
-- title:
--   Claim 22 (computational-basis extractor) (corrected: AoKs complete)
-- statement:
--   For every instantiation of the protocol of §5.2 with a succinct collision-resistant commitment and a state-preserving AoK scheme, and every polynomial-size family of functions $f$: for every constant $C_1$ there is $C_2$ such that for every $\delta=1/\mathrm{poly}(\lambda)$, fixed input $y$ and QPT prover (given the random commitment key) passing the computational basis test with probability $\ge1-C_1\delta$, there is a QPT isometry $E^{(comp)}$ on the prover's registers plus a register $E$ with $\mathrm{Tr}(\Pi^{(eq)}_{VE}(\mathrm{Id}\otimes E^{(comp)})|\varphi\rangle\langle\varphi|(\mathrm{Id}\otimes E^{(comp)})^\dagger)\ge1-C_2\delta-\mathrm{negl}(\lambda)$ (averaged over the key), where $\Pi^{(eq)}$ accepts $E=(b,s_b,f(x_b,y))$, $b\in\{0,1\}$, controlled on the verifier's register, and $|\varphi\rangle$ is the joint state after the first round (Eq. (2)).
--
--   Differences from the source:
--   - generalization: the protocol of §5.2 built from a succinct collision-resistant commitment and a state-preserving AoK ("assume the existence of") → every instantiation with any succinct collision-resistant commitment and any AoK scheme satisfying Definition 11; reason: the paper's protocol is one instantiation
--   - correction: Definition 11 (state-preserving AoK) with succinctness and extraction only → Definition 11 also requires completeness: the honest prover with a valid witness is accepted with probability 1 − negl(λ); reason: an argument of knowledge is complete; as printed, a verifier that always rejects satisfies Definition 11 (counterexample), and the compiler (p. 34) needs honest AoK runs to accept
--   - reading: 1 − O(δ) (hypothesis) and 1 − O(δ) (conclusion) → for every constant C₁ there is C₂: pass probability ≥ 1 − C₁δ for all λ implies the bound ≥ 1 − C₂δ − negl(λ); reason: O(·) constants are independent of δ, the prover and λ; the extraction and collision-resistance steps lose negl(λ)
--   - reading: the purified joint state after the first round for a QPT adversary, y fixed in the experiment → a QPT prover that receives the uniformly random public commitment key in designated wires; y is a fixed sequence; probabilities and weights are averaged over the key; the purification register is traced out; reason: the commitment key is sampled in the experiment and public; Tr(Π…) depends only on the traced state
--   - reading: the computational and Hadamard tests of the iterative protocol of §5.2 → one iteration: claw state, reply (c, d) (abort if d = 0^λ), the verifier announces the round, then the test with the two AoKs (relations: opening of c̃; Com(u,v,w) = c̃, Com(y) = c and the test condition); reason: the tests are performed in a single iteration after the first round
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Claim 22, p. 22

import Mathlib
import Definitions.hex_3e.hex_8b.Def_ModularQMA_SFS

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Claim 22** (p. 22, Computational-basis Extractor). For the protocol of §5.2 with a succinct
collision-resistant commitment and a state-preserving succinct AoK scheme, every constant `C₁`
has a constant `C₂` such that: for every `δ = 1/poly(λ)`, every fixed input `y` and every QPT
prover (given the random commitment key) that passes the computational basis test with probability at
least `1 − C₁δ`, there is a QPT isometry `E^{(comp)}` on the prover's registers plus a register
`E` such that the purified joint state after the first round (Eq. (2)) satisfies
`Tr(Π (Id ⊗ E)|φ⟩⟨φ|(Id ⊗ E)†) ≥ 1 − C₂δ − negl(λ)` for `Π^{(eq)}_{VE}` (`E = (b, s_b, f(x_b, y))`). -/
theorem claim_22 : ∀ Com : Commitment, Com.IsSuccinctCR → ∀ Sch : AoKScheme,
    Sch.IsStatePreservingAoK → ∀ Fs : ℕ → SFSFun, PolyBound (fun lam => (Fs lam).size) →
    ∀ C₁ : ℝ, ∃ C₂ : ℝ, ∀ q : Polynomial ℕ, PosPoly q → ∀ ys : (lam : ℕ) → Basis (Fs lam).ℓ,
      ∀ S : ℕ → Server, IsQPTServer S → ∀ keyW : (lam : ℕ) → List (Fin (S lam).nP),
        (∀ lam, 1 - C₁ * invPoly q lam ≤
          passAvg Com Sch (Fs lam) lam (ys lam) .comp (S lam) (keyW lam)) →
        ∃ E : (lam : ℕ) → IsoCirc (S lam).nP (1 + (lam + (Fs lam).m)), IsQPTIso E ∧
          ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
            1 - C₂ * invPoly q lam - μ lam ≤
              avg fun key : Basis (Com.keyLen lam) =>
                eqWeight ((S lam).withKey (keyW lam) (toBits key)) (Fs lam) lam (ys lam) (E lam) := by sorry

end ModularQMA
