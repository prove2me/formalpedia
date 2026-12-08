-- Prove2me | Theorems.hex_1c.hex_1b.Thm_AmortChanDiv_lemma_9
-- name    : AmortChanDiv.lemma_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:38.905743+00:00
-- url     : https://prove2.me/theorems/1c1bd740-1c8c-542f-920f-836e3c02056c
-- title:
--   Lemma 9 — restriction to symmetric inputs for jointly covariant channels
-- statement:
--   Let $N,M$ be jointly covariant (76) with respect to a finite group $G$ ($U_g$ on $A$, $V_g$ on $B$). Then $\mathbf D^{\mathcal A}(N\|M)$ equals the supremum of $\mathbf D(N(\rho_{RA})\|M(\sigma_{RA}))-\mathbf D(\rho_{RA}\|\sigma_{RA})$ over finite $R$ and states with $\rho_A=\frac1{|G|}\sum_gU_g\rho_AU_g^\dagger$ and $\sigma_A=\frac1{|G|}\sum_gU_g\sigma_AU_g^\dagger$ (77).
--
--   Differences from the source:
--   - reading: "it suffices to optimize D^A(N‖M) over states such that (77)" → amortD D N M equals the supremum restricted to twirl-invariant marginals; reason: ≥ is immediate; the equality is the content of the claim
--   - reading: jointly covariant with respect to a group G: unitary channels U^g_A, V^g_B for g ∈ G (76) → IsJointlyCovariant: U_g, V_g unitary, U_{gh} = U_g ∘ U_h as channels, and the two intertwining relations; reason: "with respect to a group" means g ↦ U^g is a group action by unitary channels (a projective representation), which the twirl (77) uses
--   - encoding: generalized divergence D : S(A)×S(A) → ℝ∪{+∞} obeying data processing (45) for arbitrary systems and channels → D : DivFamily (a function on every finite system) with IsGenDiv D: never −∞ on states and data processing under every CPTP map between finite systems; reason: same objects; values off states are never used
--   - encoding: quantum channels N, M ∈ Q(A→B) between finite systems; reference systems R of arbitrary finite dimension → MatrixMap a b ℂ with IsCPTP; references Fin (k+1) for every k : ℕ, I_R ⊗ N as idTensor; A nonempty; reason: relabelling of finite bases; every finite nonzero dimension occurs; nonzero dimensions are the standing assumption of p. 5
--   - encoding: D(N(ρ)‖M(σ)) − D(ρ‖σ) in (52)/(118), undefined when both terms are +∞ → EReal subtraction (⊤ − ⊤ = ⊥): a pair with D(ρ‖σ) = +∞ never raises the supremum; reason: only excludes the undefined ∞ − ∞ terms
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 9, p. 17

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 9** (Symmetries, p. 17). For channels jointly covariant (76) with respect to a finite
group `G`, it suffices to optimize `D^A(N‖M)` over pairs of states whose reduced states on `A` are
invariant under the group twirl (77). -/
theorem lemma_9 [Nonempty a] {G : Type} [Group G] [Fintype G] (D : DivFamily) (hD : IsGenDiv D)
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M) (U : G → Matrix a a ℂ) (V : G → Matrix b b ℂ)
    (hcov : IsJointlyCovariant N M U V) :
    amortD D N M =
      ⨆ (k : ℕ) (ρ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
        (σ : Matrix (Fin (k + 1) × a) (Fin (k + 1) × a) ℂ)
        (_ : IsDensity ρ ∧ IsDensity σ ∧ twirl U (marginalA ρ) = marginalA ρ ∧
          twirl U (marginalA σ) = marginalA σ),
        (D (Fin (k + 1) × b) (idTensor (Fin (k + 1)) N ρ) (idTensor (Fin (k + 1)) M σ) -
          D (Fin (k + 1) × a) ρ σ) := by sorry

end AmortChanDiv
