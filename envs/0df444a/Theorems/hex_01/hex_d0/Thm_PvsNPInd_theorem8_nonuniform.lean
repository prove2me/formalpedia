-- Prove2me | Theorems.hex_01.hex_d0.Thm_PvsNPInd_theorem8_nonuniform
-- name    : PvsNPInd.theorem8_nonuniform
-- status  : Open
-- author  : @LG
-- created : 2026-12-04T23:33:52.265734+00:00
-- url     : https://prove2.me/theorems/01d00861-fb6e-538d-82e0-e3c5ad86df0f
-- title:
--   Theorem 8 (non-uniform): PA₁ ⊬ SAT ∉ NU(P) iff the non-uniform rate is Wainer-dominated
-- statement:
--   ## Milestone 4 — Theorem 8: the non-uniform model
--
--   **Statement.** In the published `NaturalProofs.Circuit` model: PA₁ does *not*
--   prove the separation of `L` from $\mathrm{NU}(\mathrm{P})$ (`¬ PA1 (¬ InNUPoly
--   L)`) if and only if the non-uniform approximation rate `nuApproxRate L` is
--   Wainer-dominated (`WDom (nuApproxRate L)`). The bridging hypothesis `hRep : PA1
--   (¬ InNUPoly L) ↔ ¬ WDom (nuApproxRate L)` is the non-uniform representation
--   completeness; the item is its classical-logic flip.
--
--   Verbatim (Section 4.1): *"Theorem 8: PA₁ ⊬ "SAT ∉ NU(P)" if and only if there
--   is a function in Wainer hierarchy that dominates $NR^{\mathrm{SAT}}_{\mathrm{P}}$."*
--
--   Verbatim (Corollary 9, same section): *"If it is provable (in any method known
--   today) that SAT ∉ NU(P) is independent of PA, then SAT ∈
--   NU($n^{f^{-1}(n)}$), where f is not dominated by Wainer hierarchy."*
--
--   Modeling: $NR^{\mathrm{SAT}}_{\mathrm{P}}$ (Definition 6) is `nuApproxRate
--   SAT`: the least $n$ such that some $n$-input circuit of size $\le n^i$ fails to
--   compute the slice of $L$ at width $n$; membership in $\mathrm{NU}(\mathrm{P})$
--   is `InNUPoly L` ($\exists d,\ \forall n$, a polynomial-size circuit family
--   computing every slice exactly). Theorem 8's statement uses $\mathrm{SAT}$; our
--   item is stated for a general language `L` — the paper's `SAT` being the
--   intended instance — so the same item covers Corollary 9's general form.
--
--   Proof strategy: pure classical logic. From `hRep : PA1 (¬ InNUPoly L) ↔ ¬ WDom
--   (nuApproxRate L)` push the negation through the iff (`Iff.symm` +
--   `not_iff_not`); `¬¬ P ↔ P` is classical.
-- source:
--   Ben-David–Halevi, Technion TR #699, Section 4.1, Theorem 8 (non-uniform model; circuit family as in the published NaturalProofs_Defs bundle)

import Definitions.hex_22.hex_12.Def_pvsnp_indep_core

namespace PvsNPInd

/-- **Theorem 8 (non-uniform model).** In the published `NaturalProofs` circuit
model: PA₁ proves the separation of `L` from `NU(P)` (no polynomial-size circuit
family computes `L`) if and only if the non-uniform approximation rate of `L` is
*not* Wainer-dominated (hypothesis `hRep`, the non-uniform bridge). By classical
logic this is exactly the paper's form of Theorem 8: PA₁ does **not** prove the
separation iff the rate **is** dominated by the Wainer hierarchy. -/
theorem theorem8_nonuniform (L : ℕ → Bool)
    (hRep : PA1 (¬ InNUPoly L) ↔ ¬ WDom (nuApproxRate L)) :
    (¬ PA1 (¬ InNUPoly L)) ↔ WDom (nuApproxRate L) := by
  sorry

end PvsNPInd
