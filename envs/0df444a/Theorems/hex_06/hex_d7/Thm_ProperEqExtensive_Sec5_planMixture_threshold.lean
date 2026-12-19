-- Prove2me | Theorems.hex_06.hex_d7.Thm_ProperEqExtensive_Sec5_planMixture_threshold
-- name    : ProperEqExtensive.Sec5.planMixture_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:30:50.132459+00:00
-- url     : https://prove2.me/theorems/06d7137d-5877-53c1-9ab7-694cb9e47795
-- title:
--   Explicit $\eta^*$ for the plan-mixture local search
-- statement:
--   This is an explicit numeric threshold for the plan-mixture local search of Theorem 5.7(3). A single, polynomially-describable value $\eta^*$ already certifies an exact proper equilibrium.
--
--   Let $\Gamma$ be an extensive-form game with $L$ leaf terms, players $1,\dots,n$, and $d_j$ sequences for player $j$. Suppose that the payoffs become integers of absolute value at most $P$ after scaling by a positive integer $Q$: for every leaf term $z$ and player $i$, $Q\,\mathrm{pay}_i(z)\in\mathbb Z$ and $|Q\,\mathrm{pay}_i(z)|\le P$. Fix, for each player $i$, a ranking $\pi_i$ of its sequences and pure plans $b_{i,\sigma}$ through each sequence $\sigma$, and consider the plan mixtures
--
--   $$
--   x_i(\eta)=\frac{\sum_\sigma \eta^{\pi_i(\sigma)}\,b_{i,\sigma}}{\sum_\sigma\eta^{\pi_i(\sigma)}} .
--   $$
--
--   Let $0<\eta\le 1/2$ satisfy
--
--   $$
--   \eta\,\Big(L\,P\prod_{j}d_j+1\Big)<1,
--   $$
--
--   and suppose that at this $\eta$ no player $i$ can increase $u_i(x(\eta))$ by switching unilaterally to any other plan mixture $x_i'(\eta)$, built from a ranking $\pi_i'$ and pure plans $b'_{i,\sigma}$ through $\sigma$. Then:
--
--   1. $x(\eta)$ is a $2\eta$-sequentially proper equilibrium;
--   2. the pure profile that plays, for each player $i$, the plan $b_{i,\sigma}$ of its top-ranked sequence ($\pi_i(\sigma)=0$) is an exact normal-form proper equilibrium.
--
--   The threshold makes the $\mathsf{PLS}$ membership of Theorem 5.7(3) concrete. The local search can run at a fixed value $\eta^*$ whose bit length is polynomial in the input, with the potential evaluated at $\eta^*$, instead of comparing polynomials in $\eta$ symbolically. A local optimum of that search directly yields an exact proper equilibrium.
--
--   **Formalization Note** Leaf terms are `Γ.terms`, with rational payoffs `t.pay`; $d_j$ is `(Γ.T j).m`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 5.7(3) and its proof (PDF pp. 17-18), building on Lemma 4.1 and Theorem 4.2; refines Sec5.planMixture_nash_proper.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec5

open ProperEqExtensive

theorem planMixture_threshold (Γ : EFG) (π : ∀ i, Fin (Γ.T i).m ≃ Fin (Γ.T i).m)
    (b : ∀ i, Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ) (hb : ∀ i σ, b i σ ∈ (Γ.T i).pureThrough σ)
    (Q P : ℕ) (hQ : 0 < Q)
    (hpay : ∀ t ∈ Γ.terms, ∀ i, ∃ z : ℤ, (Q : ℚ) * t.pay i = z ∧ |z| ≤ P)
    (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hηs : η * ((Γ.terms.length * (P * ∏ j, (Γ.T j).m) : ℕ) + 1) < 1)
    (hnd : ∀ i (π' : Fin (Γ.T i).m ≃ Fin (Γ.T i).m) (b' : Fin (Γ.T i).m → Fin (Γ.T i).m → ℝ),
        (∀ σ, b' σ ∈ (Γ.T i).pureThrough σ) →
        Γ.U i (Function.update
            (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) i
            (fun τ => (∑ σ, η ^ (π' σ : ℕ) * b' σ τ) / ∑ σ, η ^ (π' σ : ℕ))) ≤
          Γ.U i (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ))) :
    Γ.IsEpsSeqProperEq (2 * η)
        (fun j τ => (∑ σ, η ^ (π j σ : ℕ) * b j σ τ) / ∑ σ, η ^ (π j σ : ℕ)) ∧
      Γ.IsNFProperEqPoint (fun i => b i ((π i).symm ⟨0, Fin.pos (Γ.T i).root⟩)) := by sorry

end ProperEqExtensive.Sec5
