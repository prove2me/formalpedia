-- Prove2me | Theorems.hex_3d.hex_14.Thm_ApproxHolevo_corollary_II_5
-- name    : ApproxHolevo.corollary_II_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:14:42.106837+00:00
-- url     : https://prove2.me/theorems/3d14c288-9260-50de-ba61-363bab983486
-- title:
--   Corollary II.5 (corrected: one-design with $\operatorname{Tr}(\rho)\pi_A$): channel divergence attained at the maximally entangled state
-- statement:
--   Let $\mathcal N_{A\to B},\mathcal M_{A\to B}$ be quantum channels that are jointly covariant with respect to unitary representations $\{(U_A(g),V_B(g))\}_{g\in G}$ of a finite group $G$, where $\{U_A(g)\}$ is a one-design. Then for every generalized divergence $\mathbf D$
--   $$\mathbf D(\mathcal N\Vert\mathcal M)=\mathbf D((\mathrm{id}_R\otimes\mathcal N)(\Phi_{RA})\Vert(\mathrm{id}_R\otimes\mathcal M)(\Phi_{RA})),$$
--   with $|\Phi\rangle_{RA}=|A|^{-1/2}|\gamma\rangle_{RA}$ the maximally entangled state.
--
--   Differences from the source:
--   - correction: one-design: (1/|G|) Σ_g U(g)ρU(g)† = π_A for all ρ_A ∈ B(H_A) (p. 6) → (1/|G|) Σ_g U(g)ρU(g)† = Tr(ρ)·π_A for all ρ; reason: the printed identity fails for Tr ρ ≠ 1 (ρ = 0 gives 0 = π_A); both sides of the intended identity are linear in ρ and agree with the printed one on states, which is how the paper uses it (Pauli example p. 7 has the same slip)
--   - reading: a group G (with averages 1/|G|) → a finite group G (Fintype); reason: |G| and finite sums over G appear in the statement and its definitions
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: a generalized divergence D: D × P → ℝ monotone under quantum channels (Definition II.1) → a structure giving D on every finite type with data processing under every channel between any two finite types; reason: Definition II.1 on generic Hilbert spaces; cross-system monotonicity is what the paper uses for isometric and tensor invariance
--   - encoding: D(N‖M) = sup over mixed ρ_RA with arbitrarily large R (Definition II.2) → EReal supremum over states on ℂ^r ⊗ A for every r; reason: the supremum can be +∞; every finite reference is some ℂ^r
--   - reading: quantum systems A (finite-dimensional Hilbert spaces carrying states) → A nonempty ([Nonempty A]); reason: states exist only for dim H_A ≥ 1; for a 0-dimensional A the statement degenerates (the SDP feasible set is all of ℝ, resp. the channel divergence and χ over an empty set of states are −∞ / 0) and is not the paper's claim
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Corollary II.5, p. 5

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_0d.hex_5a.Def_ApproxHolevo_Divergence
import Definitions.hex_d0.hex_32.Def_ApproxHolevo_Covariance

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Corollary II.5**, arXiv:1709.01111v3, p. 5. Let `N, M : A → B` be channels jointly covariant
with respect to unitary representations `{(U_A(g), V_B(g))}_{g ∈ G}` of a finite group `G`, where
`{U_A(g)}` is a one-design. Then for every generalized divergence `D`,
`D(N‖M) = D((id_R ⊗ N)(Φ_{RA}) ‖ (id_R ⊗ M)(Φ_{RA}))`, `Φ` the maximally entangled state. -/
theorem corollary_II_5 (Dv : GenDivergence) {G A B : Type} [Group G] [Fintype G]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B]
    (U : G →* Matrix.unitaryGroup A ℂ) (V : G →* Matrix.unitaryGroup B ℂ)
    (N M : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N) (hM : IsChannel M)
    (hcN : IsCovariant (fun g => (U g : Matrix A A ℂ)) (fun g => (V g : Matrix B B ℂ)) N)
    (hcM : IsCovariant (fun g => (U g : Matrix A A ℂ)) (fun g => (V g : Matrix B B ℂ)) M)
    (h1 : IsOneDesign (fun g => (U g : Matrix A A ℂ))) :
    chanDiv Dv N M = ((Dv.D (idTensor N (maxEnt A)) (idTensor M (maxEnt A)) : ℝ) : EReal) := by sorry

end ApproxHolevo
