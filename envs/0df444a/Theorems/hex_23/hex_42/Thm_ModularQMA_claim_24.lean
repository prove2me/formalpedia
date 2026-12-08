-- Prove2me | Theorems.hex_23.hex_42.Thm_ModularQMA_claim_24
-- name    : ModularQMA.claim_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:10.327458+00:00
-- url     : https://prove2.me/theorems/23428e79-d62f-5e4a-82e7-54bdb920543b
-- title:
--   Claim 24 (efficient simulator) (corrected: AoKs complete)
-- statement:
--   For every instantiation of the protocol of §5.2 with a succinct collision-resistant commitment and a state-preserving AoK scheme, and every polynomial-size family of functions $f$: for every constant $C_1$ there is $C_2$ such that for every $\delta=1/\mathrm{poly}(\lambda)$, fixed input $y$, QPT prover (given the random commitment key, its message register holding the claw register) passing the computational and Hadamard tests with probability $\ge1-C_1\delta$, and every QPT isometry $E^{(comp)}$ satisfying the conclusion of Claim 22 with $C_1$, there is a QPT simulator $\mathrm{Sim}$ acting on $SA$ such that, averaged over the key, $\mathrm{Tr}_R|\phi_{adv}\rangle$ (Eq. (6)) and $\mathrm{Tr}_R\,\mathrm{Sim}(|\psi_{tar}\rangle_{RVS}\otimes|\alpha\rangle_A)$ are within symmetric trace distance $C_2\sqrt\delta+\mathrm{negl}(\lambda)$, where $|\psi_{tar}\rangle=2^{-(2n+2\lambda+3)/2}\sum|x_0,x_1,s_0,s_1,\theta_0,\theta_1\rangle_R|\cdot\rangle_V(-1)^{\theta_b}|b,s_b,f(x_b,y)\rangle_S$ and $|\alpha\rangle$ is the prover's auxiliary state.
--
--   Differences from the source:
--   - generalization: the protocol of §5.2 built from a succinct collision-resistant commitment and a state-preserving AoK ("assume the existence of") → every instantiation with any succinct collision-resistant commitment and any AoK scheme satisfying Definition 11; reason: the paper's protocol is one instantiation
--   - correction: Definition 11 (state-preserving AoK) with succinctness and extraction only → Definition 11 also requires completeness: the honest prover with a valid witness is accepted with probability 1 − negl(λ); reason: an argument of knowledge is complete; as printed, a verifier that always rejects satisfies Definition 11 (counterexample), and the compiler (p. 34) needs honest AoK runs to accept
--   - generalization: |φ_adv⟩ built with the E^{(comp)} of Claim 22 → for every QPT isometry satisfying the conclusion of Claim 22 (with the constant C₁); reason: the proof uses only that property of E^{(comp)}
--   - reading: ≈_{O(√δ)} with "1 − O(δ)" passing → for every C₁ there is C₂ with symmetric trace distance ≤ C₂√δ + negl(λ), averaged over the key; reason: asymptotic reading; tdSym is ½‖·‖₁ + ½|Tr difference|, and |φ_adv⟩ is subnormalized
--   - reading: the purified joint state after the first round for a QPT adversary, y fixed in the experiment → a QPT prover that receives the uniformly random public commitment key in designated wires; y is a fixed sequence; probabilities and weights are averaged over the key; the purification register is traced out; reason: the commitment key is sampled in the experiment and public; Tr(Π…) depends only on the traced state
--   - encoding: the claw state is sent on register S → the prover's message register holds the whole claw register (1 + n + 2λ ≤ its size); reason: in the paper S is the full register sent; a smaller message register would truncate it
--   - reading: |φ_adv⟩ of Eq. (6) with the registers R (including |ξ⟩) → Tr_R|φ_adv⟩ computed directly: for each (z₀, z₁) and measured reply with d ≠ 0^λ, Σ_b Π^{(eq,b)} E^{(comp)} K_b|α⟩ with V = (x₀, x₁, s₀, s₁, θ₀, θ₁); reason: R holds classical copies of the verifier's values and the |ξ⟩ are orthonormal, so the trace does not depend on them
--   - encoding: ε = 1/poly(λ) given to the parties → ε(λ) = 1/q(λ) for a polynomial q ≥ 1; the parties receive k = q(λ) (in unary for machines); reason: same parameter regime
--   - encoding: QPT provers, PPT verifiers, interactive protocols, measurements and classical messages → provers are `Server`s (message register, private register with arbitrary initial state, one Clifford+T circuit per move); verifiers are programs (coins, uniform samples, classical or quantum messages, measured replies) or canonical verifiers run by one multi-stack machine; communication counts message and reply lengths; reason: standard equivalent model of quantum interactive protocols with deferred measurement; polynomial overhead only
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Claim 24, p. 26

import Mathlib
import Definitions.hex_3e.hex_8b.Def_ModularQMA_SFS

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem PolyTimeComputable)

namespace ModularQMA

/-- **Claim 24** (p. 26, Efficient Simulator). For the protocol of §5.2 with a succinct
collision-resistant commitment and a state-preserving succinct AoK scheme, every constant `C₁`
has a constant `C₂` such that: for every `δ = 1/poly(λ)`, every fixed input `y`, every QPT
prover (given the random commitment key, its message register holding the claw register) that
passes the computational and the Hadamard test with probability at least `1 − C₁δ`, and every QPT
isometry `E^{(comp)}` as in Claim 22 (with `Tr(Π^{(eq)}…) ≥ 1 − C₁δ − negl(λ)`), there is a QPT
simulator `Sim` acting on `S A` with `Tr_R|φ_adv⟩ ≈_{C₂√δ + negl(λ)} Tr_R Sim(|ψ_tar⟩ ⊗ |α⟩_A)`
in trace distance (averaged over the key), `|φ_adv⟩` as in Eq. (6). -/
theorem claim_24 : ∀ Com : Commitment, Com.IsSuccinctCR → ∀ Sch : AoKScheme,
    Sch.IsStatePreservingAoK → ∀ Fs : ℕ → SFSFun, PolyBound (fun lam => (Fs lam).size) →
    ∀ C₁ : ℝ, ∃ C₂ : ℝ, ∀ q : Polynomial ℕ, PosPoly q → ∀ ys : (lam : ℕ) → Basis (Fs lam).ℓ,
      ∀ S : ℕ → Server, IsQPTServer S → ∀ keyW : (lam : ℕ) → List (Fin (S lam).nP),
        (∀ lam, 1 + ((Fs lam).n + (lam + lam)) ≤ (S lam).nM) →
        (∀ lam, 1 - C₁ * invPoly q lam ≤
            passAvg Com Sch (Fs lam) lam (ys lam) .comp (S lam) (keyW lam) ∧
          1 - C₁ * invPoly q lam ≤
            passAvg Com Sch (Fs lam) lam (ys lam) .had (S lam) (keyW lam)) →
        ∀ E : (lam : ℕ) → IsoCirc (S lam).nP (1 + (lam + (Fs lam).m)), IsQPTIso E →
        (∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, 1 - C₁ * invPoly q lam - μ lam ≤
          avg fun key : Basis (Com.keyLen lam) =>
            eqWeight ((S lam).withKey (keyW lam) (toBits key)) (Fs lam) lam (ys lam) (E lam)) →
        ∃ Sim : (lam : ℕ) → SimSA (1 + (lam + (Fs lam).m)) (S lam).nP
            ((S lam).nP + (E lam).extra + (1 + (lam + (Fs lam).m))),
          PolyBound (fun lam => (Sim lam).size) ∧
          ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
            (avg fun key : Basis (Com.keyLen lam) =>
              tdSym
                (phiAdv ((S lam).withKey (keyW lam) (toBits key)) (Fs lam) lam (ys lam) (E lam))
                ((Sim lam).onV (psiTar (Fs lam) lam (ys lam))
                  ((S lam).withKey (keyW lam) (toBits key)).init)) ≤
              C₂ * Real.sqrt (invPoly q lam) + μ lam := by sorry

end ModularQMA
