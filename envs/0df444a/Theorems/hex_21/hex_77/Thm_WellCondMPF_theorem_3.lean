-- Prove2me | Theorems.hex_21.hex_77.Thm_WellCondMPF_theorem_3
-- name    : WellCondMPF.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:21.581535+00:00
-- url     : https://prove2.me/theorems/21774ae4-6b7e-5fae-a204-0c01484906f3
-- title:
--   Theorem 3 (commutator dependence: the error of a multiproduct formula lies in the span of products of nested commutators of depth $>\alpha$)
-- statement:
--   Let $h_1,\dots,h_N$ be elements of a complex algebra $A$ and $H=\sum_jh_j$. Let $U_\alpha$ be a product formula $\prod_l e^{-ic_l\Delta h_{j_l}}$ of order $\alpha$, i.e. $U_\alpha(\Delta)e^{i\Delta H}-I=O(\Delta^{\alpha+1})$, and let $(\vec k,\vec a)$ be an order-$2m$ multiproduct formula on $U_\alpha$ (positive integers $k_j$, system (A2)), $U_{\vec k}(\Delta)=\sum_ja_jU_\alpha(\Delta/k_j)^{k_j}$. Then, as formal power series in $\Delta$, every coefficient of the error
--
--   $$U_{\vec k}(\Delta)e^{i\Delta H}-I$$
--
--   lies in the complex linear span of the products $c_1\cdots c_p$ ($p\ge1$) of left-nested commutators $c_i=[h_{j_\beta},[\cdots,[h_{j_2},h_{j_1}]\cdots]]$ of depth $\beta>\alpha$. That is, the error depends on the Hamiltonian terms only through commutators nested to depth $\beta>\alpha$.
--
--   Differences from the source:
--   - reading: the error 'depends on Hamiltonian terms that all occur in commutators [h_jβ, [⋯, [h_j2, h_j1]⋯]] nested to depth β > α' → every Δ^n coefficient of U_k(Δ)e^{iΔH} − I lies in the ℂ-span of products c_1⋯c_p (p ≥ 1) of left-nested commutators of depth β > α; reason: this is what the proof establishes: in Lam's expansion W(T) = Σ_n Δ^n Σ ξ(m)C_{m_1}⋯C_{m_l} the factors C_1, …, C_α vanish and C_m (m > α) are nested commutators of depth m
--   - encoding: operator-valued functions of Δ and their Taylor expansion → formal power series in Δ over A with the explicitly defined series e^{Δx} = Σ x^nΔ^n/n!; reason: for matrices the Taylor coefficients of the entire functions are exactly these formal coefficients
--   - generalization: Hamiltonian terms h_j (Hermitian matrices) → arbitrary elements h_j of an arbitrary complex algebra A; reason: Hermitian matrices in the matrix algebra are an instance; the conclusion is an algebraic identity of coefficients
--   - generalization: U_α a symmetric order-α product formula (Appendix A), α the order of a symmetric formula → any finite product of exponentials e^{−ic_lΔh_{j_l}} (real c_l) of order α, α any natural number; reason: symmetric product formulas of order α are instances; the proof uses only the order condition U_α(Δ)e^{iΔH} − I = O(Δ^{α+1})
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Theorem 3, p. 5

import Mathlib
import Definitions.hex_a1.hex_fc.Def_WellCondMPF_FormalExp

set_option autoImplicit false

namespace WellCondMPF

/-- **Theorem 3** (commutator dependence of multiproduct formulas; arXiv:1907.11679v2,
Theorem 3, p. 5). Let `h_1, …, h_N` be elements of a complex algebra `A`, `H = Σ_j h_j`, let `P`
be an order-`α` product formula and `(k, a)` an order-`2m` multiproduct formula on it (system
(A2)). Then every `Δ^n` coefficient of the error `U_k(Δ) e^{iΔH} − I` lies in the complex linear
span of the products `c_1 ⋯ c_p` (`p ≥ 1`) of left-nested commutators
`[h_{j_β}, [⋯, [h_{j_2}, h_{j_1}]⋯]]` of depth `β > α`. -/
theorem theorem_3 {A : Type*} [Ring A] [Algebra ℂ A] {N : ℕ} (h : Fin N → A)
    (α m : ℕ) (P : List (Fin N × ℝ)) (hP : IsOrder h α P)
    {M : ℕ} (k : Fin M → ℕ) (a : Fin M → ℝ) (hka : IsMPFAlpha α m k a) :
    ∀ n : ℕ, PowerSeries.coeff n (errSeries h (mpfSeries h P k a)) ∈
      Submodule.span ℂ (commProducts h α) := by sorry

end WellCondMPF
