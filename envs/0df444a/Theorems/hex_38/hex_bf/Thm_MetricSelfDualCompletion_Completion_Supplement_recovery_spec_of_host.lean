-- Prove2me | Theorems.hex_38.hex_bf.Thm_MetricSelfDualCompletion_Completion_Supplement_recovery_spec_of_host
-- name    : MetricSelfDualCompletion.Completion.Supplement.recovery_spec_of_host
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:23:38.394435+00:00
-- url     : https://prove2.me/theorems/38bf7c5b-02a2-5f4a-8c05-061dcb3eba78
-- title:
--   Lemma 15 (i)-(v): metric and recovery properties of the self-dual completion
-- statement:
--   This is the mathematical content of Lemma 15 (all clauses except the algorithmic one), for every linear recovery map.
--
--   Let $m,s,H$ be positive integers with $sm\le H$. Let $M\le\mathbb F_2^N$ be self-dual. Let $\tau:\mathbb F_2^m\to\mathbb F_2^N$ be injective and linear, with self-orthogonal image $W$ and $\mathrm{wt}(\tau x)=s\,\mathrm{wt}(x)$. Assume $M$ is protected through $H$:
--   $$\mathrm{wt}(u+\tau x)>H\quad\text{for all } u\in M\setminus\{0\} \text{ and all } x .$$
--   For $C\le\mathbb F_2^m$ put $K=M\cap\tau(C)^\perp$, $A=K+\tau(C)$ and $D=A+W$.
--
--   Let $\rho:\mathbb F_2^N\to\mathbb F_2^m$ be any linear map with $\rho(K)=0$ and $\rho\circ\tau=\mathrm{id}$. Then every property of Lemma 15 (i)-(v) holds for $\rho$ (the predicate `RecoverySpec`):
--
--   1. $A$ is self-dual.
--   2. $\tau$ induces an isomorphism $\mathbb F_2^m/C\cong D/A$ whose inverse is induced by $\rho$.
--   3. All pairwise coset distances are multiplied by $s$:
--   $$\mathrm{dist}(\tau x+\tau y,A)=s\cdot\mathrm{dist}(x+y,C).$$
--   4. For every $y$ and every $0\le r\le H$,
--   $$\{p\in\tau y+A:\mathrm{wt}(p)\le r\}=\tau\{x\in y+C:\mathrm{wt}(x)\le\lfloor r/s\rfloor\}.$$
--   5. $d(A)=s\,d(C)$ if $C\ne0$, and $d(A)>H$ if $C=0$.
--   6. $D=K\oplus W$ with unique decompositions, $\rho(u+\tau x)=x$, $A=\rho^{-1}(C)\cap D$, and $p+\tau\rho(p)\in A$ with $s\,\mathrm{wt}(\rho p)\le\mathrm{wt}(p)$ for $p\in D$.
--   7. $A$ is Type II when $M$ and $W$ are doubly even.
--   8. $A$ is Type I when $M\cap W^\perp$ has a word of weight $2 \bmod 4$.
--
--   Combined with an algorithm computing a basis of $A$ and such a $\rho$, this yields Lemma 15.
-- source:
--   STOC 2027 submission #5, Appendix A.1, Lemma 15 (printed pp. 15-16), clauses (i)-(v); generalizes Lemma 8 and equations (13)-(14)

import Mathlib
import Definitions.hex_97.hex_81.Def_MetricSelfDualCompletion_Completion_Supplement_Recovery

namespace MetricSelfDualCompletion.Completion.Supplement

open QAlgorithms

theorem recovery_spec_of_host {m N : ℕ} (s H : ℕ) (M : Code N) (τ : V m →ₗ[ZMod 2] V N)
    (C : Code m) (ρ : V N →ₗ[ZMod 2] V m)
    (hA : HostAssumptions s H M τ)
    (hK : ∀ u ∈ generalK M τ C, ρ u = 0) (hτ : ∀ x, ρ (τ x) = x) :
    RecoverySpec s H M τ C ρ := by sorry

end MetricSelfDualCompletion.Completion.Supplement
