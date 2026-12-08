-- Prove2me | Theorems.hex_05.hex_0b.Thm_HaagEntropic_theorem_4_1
-- name    : HaagEntropic.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:33.970563+00:00
-- url     : https://prove2.me/theorems/050bf19f-2aa3-5bf0-8cc2-818fcdcab876
-- title:
--   Theorem 4.1 — Haag duality iff the conditional mutual information $I(D_m:C_n\mid A_{m,n})_\Omega$ vanishes asymptotically
-- statement:
--   Let $H$ be a Hilbert space and $A,B\subseteq B(H)$ commuting von Neumann algebras with $A=\bigvee_nA_n$, $B=\bigvee_nB_n$ for increasing sequences of full matrix algebras $A_n,B_n$ (unital in $B(H)$), and $A\vee B=B(H)$. With $D_n=A_n\vee B_n$, $C_n=D_n'$, $A_{m,n}=A_m'\cap A_n$, $B_{m,n}=B_m'\cap B_n$ and
--   $$I(D_m:C_n\mid A_{m,n})_\Omega=S(D_m\vee A_{m,n})_\Omega+S(D_m\vee B_{m,n})_\Omega-S(A_{m,n})_\Omega-S(B_{m,n})_\Omega$$
--   (Eq. (4)), the following are equivalent:
--   1. Haag duality $A=B'$;
--   2. for every unit vector $\Omega\in H$ and every $m$, $\lim_{n\to\infty}I(D_m:C_n\mid A_{m,n})_\Omega=0$;
--   3. for some unit vector $\Omega\in H$, $\lim_{m\to\infty}\lim_{n\to\infty}I(D_m:C_n\mid A_{m,n})_\Omega=0$ (the inner limits exist and tend to $0$).
--
--   Differences from the source:
--   - reading: finite-dimensional matrix algebras A_n, B_n (p. 10; 'finite matrix algebras', p. 2) → unital *-subalgebras of B(H) spanned by a system of k × k matrix units e_ij (k ≥ 1, linearly independent) with Σ_i e_ii = 1 (full matrix algebras M_k(ℂ), k ≥ 1; this forces H ≠ 0); reason: the paper treats A_n, D_n, A_{m,n} as finite type I factors (pp. 3, 10) and uses that A_m is a factor in (30), (38); unital because A_n ⊂ A is approximating B(H) with A ∨ B = B(H)
--   - encoding: commuting von Neumann algebras A = ⋁_n A_n, B = ⋁_n B_n with A ∨ B = B(H) → every A_m commutes with every B_n, A := (⋃_n A_n)″, B := (⋃_n B_n)″, and the commutant of ⋃A_n ∪ ⋃B_n is ℂ1; reason: A and B commute iff their generators do; A ∨ B = B(H) iff (A ∪ B)′ = ℂ1 by the double commutant theorem; same instances
--   - encoding: S(X)_Ω, the von Neumann entropy of the reduced state on the type I factor X → vnEntropy: infimum over maximal orthogonal families {e} of minimal projections of X of Σ_e η(⟨Ω, e Ω⟩), η(t) = −t log t, natural log; for finite factors converted to ℝ; reason: the Shannon entropy of the diagonal of ρ in an orthonormal basis is ≥ S(ρ) with equality in an eigenbasis; the value is S(ρ) on every type I factor and finite (≤ log k) on finite ones
--   - encoding: lim_{m→∞} lim_{n→∞} I(D_m : C_n | A_{m,n})_Ω = 0 in (3) → there are L_m with I(D_m : C_n | A_{m,n})_Ω → L_m as n → ∞ for every m, and L_m → 0; reason: the double limit presupposes the inner limits, which exist for every Ω by Lemma 4.2
--   - encoding: I(D_m : C_n | A_{m,n})_Ω for m ≤ n → a real number for all m, n (junk for n < m); reason: only the limits n → ∞ enter the statement
-- source:
--   arXiv:2609.13550v2, Theorem 4.1, p. 10 (PDF page 10)

import Mathlib
import Definitions.hex_9d.hex_ab.Def_HaagEntropic_Setting

/-!
Theorem 4.1 of Liu and van Luijk, *An entropic characterization of Haag duality*,
arXiv:2609.13550v2, p. 10 (the abstract entropic characterization of Haag duality).
-/

namespace HaagEntropic

open Filter Topology

/-- Theorem 4.1 (p. 10). Let `A_n`, `B_n` (`n ∈ ℕ`) be increasing sequences of unital full matrix
subalgebras of `B(H)` with every `A_m` commuting with every `B_n`, `A = ⋁ A_n`, `B = ⋁ B_n` and
`A ∨ B = B(H)`. The following are equivalent:
(1) Haag duality `A = B′`;
(2) for every unit vector `Ω` and every `m`, `lim_{n→∞} I(D_m : C_n | A_{m,n})_Ω = 0`;
(3) for some unit vector `Ω`, `lim_{m→∞} lim_{n→∞} I(D_m : C_n | A_{m,n})_Ω = 0` (the inner
limits `L_m` exist and `L_m → 0`). -/
theorem theorem_4_1 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)) (hAB : IsHaagSetting A B) :
    List.TFAE
      [HaagDuality A B,
       ∀ Ω : H, ‖Ω‖ = 1 → ∀ m : ℕ, Tendsto (fun n => cmi A B m n Ω) atTop (𝓝 0),
       ∃ Ω : H, ‖Ω‖ = 1 ∧ ∃ Lm : ℕ → ℝ,
         (∀ m : ℕ, Tendsto (fun n => cmi A B m n Ω) atTop (𝓝 (Lm m))) ∧
           Tendsto Lm atTop (𝓝 0)] := by sorry

end HaagEntropic
