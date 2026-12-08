-- Prove2me | Theorems.hex_39.hex_13.Thm_MFIrrev_Equilibrium_verif_discrete_loc
-- name    : MFIrrev.Equilibrium.verif_discrete_loc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:48:59.691034+00:00
-- url     : https://prove2.me/theorems/3913ff28-f649-563e-b896-c2349ecc9e34
-- title:
--   Discrete verification upper bound in the waiting region
-- statement:
--   Work in the regime-switching setting of Section 2 with $\delta,\rho,c,\kappa,\sigma_j>0$ and $p_j\in(0,1)$. Let $a_1,a_2>0$, and let $w(\cdot,j)\in C^2([0,\infty))$ satisfy the following conditions:
--
--   1. quadratic growth;
--   2. $w_y\le\kappa$ everywhere and $w_y=\kappa$ on $(0,a_j]$;
--   3. the HJB **equation** $(\mathcal L-\rho)w+\eta_jy-cy^2=0$, required only in the waiting region $y\ge a_j$.
--
--   Let $I$ be a control with $X^I_t\ge a_{\varepsilon_t}$ for all $t$, and let $E[\mathbf 1_BX_s^2]<\infty$ for all $s$, where $B=\{\varepsilon_0=i\}$. Write $h=T/N$, $t_k=kh$, $V_k=e^{-\rho t_k}\mathbf 1_B$ and $\Delta A_k=Y_{t_{k+1}}(e^{I_{t_{k+1}}}-e^{I_{t_k}})$.
--
--   Then there is $C\ge0$ such that for every $n>0$ and $e>0$ there is $h_0>0$ with the following property. For all $T>0$ and $N\ge1$ with $h\le h_0$,
--
--   $$\begin{aligned}E[\mathbf 1_Be^{-\rho T}w(X_T,\varepsilon_T)]\le{}&P(B)w(x,i)+\kappa E[\mathbf 1_Bx(e^{I_0}-1)]+\kappa\sum_kE[\mathbf 1_Be^{-\rho t_{k+1}}\Delta A_k]\\&+\sum_k\Big(-hE[V_k(\eta X_k-cX_k^2)]+ehE[V_k(1+X_k^2)]+ChE[V_k(1+X_k^2)\mathbf 1_{X_k>n}]\Big).\end{aligned}$$
--
--   This is the discrete upper bound of the verification argument, localised to controls that keep the state in the waiting region. Only the HJB equation on $\{y\ge a_j\}$ enters, which is all that is known about the candidate value function of Proposition 4.1. It yields $J(I^\star)\le w$ for the reflection policy $I^\star$ without assuming the variational inequality below the barrier.
--
--   **Formalization Note** Grid points are `T * k / N` in $\mathbb R_{\ge0}$, and expectations are Bochner integrals with respect to $P$ with the indicator of $B$ written as an `if`.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1 (verification theorem), pp. 26–27: Itô–Meyer expansion of e^{-ρt}w(X^⋆_t, ε_t) with (A.5)–(A.7) along a control staying in {y ≥ a_j}; time-discretised version

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem verif_discrete_loc (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1) (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (w : ℝ → Fin 2 → ℝ)
    (hw_smooth : ∀ j, ContDiffOn ℝ 2 (fun y => w y j) (Ici 0))
    (hw_growth : ∃ K : ℝ, 0 < K ∧ ∀ j, ∀ y : ℝ, 0 ≤ y → |w y j| ≤ K * (1 + |y| ^ 2))
    (hw_deriv : ∀ j, ∀ y : ℝ, 0 < y → deriv (fun z => w z j) y ≤ m.κ)
    (a : Fin 2 → ℝ) (ha : ∀ j, 0 < a j)
    (hw_eq : ∀ j, ∀ y : ℝ, 0 < y → a j ≤ y →
      genL m w y j - m.ρ * w y j + eta m Q j * y - m.c * y ^ 2 = 0)
    (hw_flat : ∀ j, ∀ y : ℝ, 0 < y → y ≤ a j → deriv (fun z => w z j) y = m.κ)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (hI : IsControl S I)
    (hXa : ∀ t ω, a (S.ε t ω) ≤ X m S x I t ω)
    (hX2 : ∀ s : ℝ≥0, Integrable (fun ω => (if S.ε 0 ω = i then (1 : ℝ) else 0) *
      X m S x I s ω ^ 2) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 0 < n → ∀ e : ℝ, 0 < e → ∃ h0 : ℝ, 0 < h0 ∧
      ∀ (T : ℝ≥0) (N : ℕ), 0 < (T : ℝ) → 0 < N → ((T / N : ℝ≥0) : ℝ) ≤ h0 →
      ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
          (Real.exp (-m.ρ * T) * w (X m S x I T ω) (S.ε T ω)) ∂P ≤
        (P (S.ε 0 ⁻¹' {i})).toReal * w x i
        + m.κ * ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) * (x * (Real.exp (I 0 ω) - 1)) ∂P
        + m.κ * ∑ k ∈ Finset.range N, ∫ ω, (if S.ε 0 ω = i then (1 : ℝ) else 0) *
            (Real.exp (-m.ρ * ((T * (k + 1) / N : ℝ≥0) : ℝ)) * Y m S x (T * (k + 1) / N) ω *
              (Real.exp (I (T * (k + 1) / N) ω) - Real.exp (I (T * k / N) ω))) ∂P
        + ∑ k ∈ Finset.range N,
            (-((T / N : ℝ≥0) : ℝ) * ∫ ω, (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) *
                (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
                (eta m Q (S.ε (T * k / N) ω) * X m S x I (T * k / N) ω
                  - m.c * X m S x I (T * k / N) ω ^ 2) ∂P
            + e * ((T / N : ℝ≥0) : ℝ) * ∫ ω, (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) *
                (if S.ε 0 ω = i then (1 : ℝ) else 0)) * (1 + X m S x I (T * k / N) ω ^ 2) ∂P
            + C * ((T / N : ℝ≥0) : ℝ) * ∫ ω, (if n < X m S x I (T * k / N) ω then
                (Real.exp (-m.ρ * ((T * k / N : ℝ≥0) : ℝ)) * (if S.ε 0 ω = i then (1 : ℝ) else 0)) *
                  (1 + X m S x I (T * k / N) ω ^ 2) else 0) ∂P) := by sorry
end MFIrrev.Equilibrium
