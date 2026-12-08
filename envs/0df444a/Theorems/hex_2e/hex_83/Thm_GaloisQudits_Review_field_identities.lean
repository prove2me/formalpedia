-- Prove2me | Theorems.hex_2e.hex_83.Thm_GaloisQudits_Review_field_identities
-- name    : GaloisQudits.Review.field_identities
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:48.725471+00:00
-- url     : https://prove2.me/theorems/2e83eb61-9cf1-50e8-8446-acfc11d835b8
-- title:
--   Sec. 2.1, Eqs. (3)-(6) — identities in $\mathbb F_q$
-- statement:
--   Let $\mathbb F_q$ be a binary extension field, $q=2^s$. Then:
--
--   1. for every $A\ge1$ and $\eta_1,\dots,\eta_A\in\mathbb F_q$, $\big(\sum_{i=1}^A\eta_i\big)^2=\sum_{i=1}^A\eta_i^2$;
--   2. the multiplicative group $\mathbb F_q^*$ is cyclic of order $q-1$; that is, there is $\mu$ with $\mathbb F_q^*=\{\mu,\mu^2,\dots,\mu^{q-1}\}$;
--   3. for every $\eta\in\mathbb F_q$,
--   $$\eta^{q-1}=\begin{cases}1&\eta\ne0\\0&\eta=0;\end{cases}$$
--   4. $\eta^q=\eta$ for every $\eta\in\mathbb F_q$.
--
--   These identities are used throughout the trace calculus of Sec. 2.1.
--
--   Differences from the source:
--   - encoding: F_q, q = 2^s, s ≥ 1 → any finite field F with Algebra (ZMod 2) F; reason: these are exactly the fields F_{2^s}, s = dim_{F_2} F ≥ 1; same instances
-- source:
--   A. Wills, A Review of Galois Qudits, arXiv:2605.18981v1, Sec. 2.1, Eqs. (3)-(6), p. 4

import Mathlib
import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace

set_option autoImplicit false

namespace GaloisQudits.Review

/-- Sec. 2.1, Eqs. (3)-(6) (arXiv:2605.18981v1, p. 4): identities in a binary extension field `F_q`. -/
theorem field_identities {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ A : ℕ, 1 ≤ A → ∀ η : Fin A → F, (∑ i, η i) ^ 2 = ∑ i, η i ^ 2) ∧
    (IsCyclic Fˣ ∧ Fintype.card Fˣ = Fintype.card F - 1 ∧
      ∃ μ : F, {η : F | η ≠ 0} = (fun i : ℕ => μ ^ i) '' Set.Icc 1 (Fintype.card F - 1)) ∧
    (∀ η : F, η ^ (Fintype.card F - 1) = if η ≠ 0 then 1 else 0) ∧
    (∀ η : F, η ^ Fintype.card F = η) := by sorry

end GaloisQudits.Review
