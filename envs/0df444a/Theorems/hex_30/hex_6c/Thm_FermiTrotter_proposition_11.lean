-- Prove2me | Theorems.hex_30.hex_6c.Thm_FermiTrotter_proposition_11
-- name    : FermiTrotter.proposition_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:50.694848+00:00
-- url     : https://prove2.me/theorems/306c7e42-150f-5dc9-acde-84c7b8458708
-- title:
--   Proposition 11 (corrected: $\sum_{q=1}^{p+1}$ and $\mu^{\gamma_q}$ in (122)–(123)) — path-counting bound of the seminorm by $\max_c\deg(c)$
-- statement:
--   Let $H=T+V$ be an interacting-electronic Hamiltonian ($\tau$ Hermitian, $V$ Hermitian) on $n$ spin orbitals, $p\ge1$, $\gamma\in\{0,1\}^{p+1}$ and $0\le\eta\le n$. Suppose that for every index tuple $\langle j_{p+1},k_{p+1}\rangle,\dots,\langle j_1,k_1\rangle$ with all $\mu^{\gamma_q}_{j_q,k_q}\ne0$ a list of fermionic paths is given whose sum is the elementary nested commutator $[H^{\gamma_{p+1}}_{j_{p+1}k_{p+1}},\cdots[H^{\gamma_2}_{j_2k_2},H^{\gamma_1}_{j_1k_1}]]$. Then
--   $$\|[H_{\gamma_{p+1}},\cdots[H_{\gamma_2},H_{\gamma_1}]]\|_\eta\le\|\tau\|_{\max}^{|\gamma|}\|\nu\|_{\max}^{p+1-|\gamma|}\max_{c_\eta}\deg(c_\eta)\quad(122),$$
--   where $|\gamma|=\sum_{q=1}^{p+1}\gamma_q$, $c_\eta$ ranges over configurations with $\eta$ electrons and $\deg$ is (123) computed from the given paths.
--
--   Differences from the source:
--   - correction: |γ| = Σ_{q=0}^{p+1} γ_q (122) and µ^{ν_q}_{j_q,k_q} ≠ 0 (123) → |γ| = Σ_{q=1}^{p+1} γ_q and µ^{γ_q}_{j_q,k_q} ≠ 0; reason: typos: γ has entries γ_1, …, γ_{p+1} only (p. 10, 22), and the coefficient of H^{γ_q}_{j_qk_q} is µ^{γ_q} by (104)–(106)
--   - generalization: paths P ▷ (…) = "the terms in the expansion" of the elementary nested commutator → any family of signed paths summing to the elementary nested commutator, for each index tuple with nonzero coefficients; reason: the proof (105)–(121) uses only that the paths sum to the commutator; the paper's expansion (Proposition 9 or (124)–(126)) is an instance
--   - reading: "interacting-electronic Hamiltonian" (1), Hermiticity never stated → τ Hermitian and V = Σ ν_{lm}N_lN_m Hermitian (not ν Hermitian); reason: a Hamiltonian is Hermitian; T Hermitian ⇔ τ Hermitian, while V Hermitian is weaker than ν Hermitian, so the weaker condition is assumed
--   - encoding: max_{c_η} deg(c_η) → ⨆ over the finite nonempty set of configurations with η electrons; reason: finite maximum; nonempty since η ≤ n
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 11 (p. 30)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic
import Definitions.hex_ed.hex_23.Def_FermiTrotter_Paths

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 11** (path-counting bound of the fermionic seminorm, p. 30). Let
`H = T + V` be an interacting-electronic Hamiltonian (1) (`τ` Hermitian, `V` Hermitian),
`p ≥ 1`, `γ ∈ {0,1}^{p+1}`, `0 ≤ η ≤ n`, and let, for every index tuple
`⟨j_{p+1},k_{p+1}⟩, …, ⟨j_1,k_1⟩` with all `µ^{γ_q}_{j_q,k_q} ≠ 0`, a list of fermionic paths
`P ▷ (H^{γ_{p+1}}_{j_{p+1}k_{p+1}}, …, H^{γ_1}_{j_1k_1})` be given whose sum is the elementary
nested commutator `[H^{γ_{p+1}}_{j_{p+1}k_{p+1}}, ⋯ [H^{γ_2}_{j_2k_2}, H^{γ_1}_{j_1k_1}]]`. Then
`‖[H_{γ_{p+1}}, ⋯ [H_{γ_2}, H_{γ_1}]]‖_η ≤ ‖τ‖_max^{|γ|} ‖ν‖_max^{p+1−|γ|} max_{c_η} deg(c_η)`
(Eq. (122)), with `|γ| = Σ_{q=1}^{p+1} γ_q` and `deg` of Eq. (123) computed from these paths. -/
theorem proposition_11 (p : ℕ) (hp : 1 ≤ p) (n η : ℕ) (hη : η ≤ n)
    (τ ν : Matrix (Fin n) (Fin n) ℂ) (hτ : τ.IsHermitian) (hV : (interaction ν).IsHermitian)
    (γ : Fin (p + 1) → Fin 2) (paths : (Fin (p + 1) → Fin n × Fin n) → List (Path n))
    (hpaths : ∀ idx ∈ nonzeroTuples τ ν γ, ((paths idx).map Path.eval).sum = elemNested γ idx) :
    seminorm η (nestedComm τ ν γ) ≤
      maxNorm τ ^ gammaWeight γ * maxNorm ν ^ (p + 1 - gammaWeight γ) *
        ⨆ c : {c : RealTsirelson.Fock n // weight c = η}, degree τ ν γ paths c.1 := by sorry

end FermiTrotter
