-- Prove2me | Theorems.hex_2c.hex_37.Thm_AdvFTQC_ErrorCorrection_claim_5_19
-- name    : AdvFTQC.ErrorCorrection.claim_5_19
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T08:12:23.708165+00:00
-- url     : https://prove2.me/theorems/2c378b08-c300-51e6-bb80-00cbe3e3c88d
-- title:
--   Claim 5.19 — in the proof of Lemma 5.18: $(g_X-g'_X)+(e_X-e'_X)\in C_Z$ implies membership in $C_Z\cap C_X^\perp$ (support $<D/2$)
-- statement:
--   Let $C=(C_X,C_Z)$ be a CSS subsystem code over $\mathbb F_q$ on the qudits $V$ with distance $\ge D$, $D\in\mathbb N$. Let $g_X,g'_X\in C_X^\perp$ and $e_X,e'_X,e_Z,e'_Z\in\mathbb F_q^V$ with $|\mathrm{supp}(e_X)\cup\mathrm{supp}(e'_X)\cup\mathrm{supp}(e_Z)\cup\mathrm{supp}(e'_Z)|<D/2$. If $(g_X-g'_X)+(e_X-e'_X)\in C_Z$, then $(g_X-g'_X)+(e_X-e'_X)\in C_Z\cap C_X^\perp$.
--
--   **Formalization Note** In the paper the claim restates Claim 5.6 inside the proof of Lemma 5.18 (p. 63), where $C$ is the disjoint union of the product codes $C_b$, of distance $\ge D$, and the support bound is $<\lambda_{\rm in}=D/2$. It differs from Claim 5.6 in its hypotheses (a lower bound $D$ on the distance, support $<D/2$).
--
--   Differences from the source:
--   - generalization: C is the [[|N|, |K|, ≥ D]] disjoint union of the subsystem product codes C_b of Lemma 5.18 → C is any CSS subsystem code with distance ≥ D; reason: the proof (that of Claim 5.6) uses only g_X − g'_X ∈ C_X^⊥ and the distance; taking C = ⊔_b C_b gives the paper's claim
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Claim 5.19, p. 63

import Mathlib
import Definitions.hex_c1.hex_c7.Def_AdvFTQC_ErrorCorrection_Codes

open scoped BigOperators Matrix

namespace AdvFTQC.ErrorCorrection

/-- **Claim 5.19** (in the proof of Lemma 5.18; arXiv:2608.16857v2, p. 63). Let `C = (C_X, C_Z)`
be a CSS subsystem code on the qudits `V` with distance `≥ D`, let `g_X, g'_X ∈ C_X^⊥`, and let
`e_X, e'_X, e_Z, e'_Z ∈ F_q^V` with `|supp(e_X) ∪ supp(e'_X) ∪ supp(e_Z) ∪ supp(e'_Z)| < D/2`. If
`(g_X − g'_X) + (e_X − e'_X) ∈ C_Z`, then `(g_X − g'_X) + (e_X − e'_X) ∈ C_Z ∩ C_X^⊥`. -/
theorem claim_5_19 {F : Type} [Field F] [Fintype F] [DecidableEq F] {V : Type} [Fintype V]
    [DecidableEq V] (C : CSSCode F V) (D : ℕ) (hD : (D : ℕ∞) ≤ C.dist)
    (gX g'X eX e'X eZ e'Z : V → F)
    (hg : gX ∈ dual C.CX) (hg' : g'X ∈ dual C.CX)
    (he : ((((((Finset.univ.filter fun v => eX v ≠ 0) ∪ Finset.univ.filter fun v => e'X v ≠ 0) ∪
      Finset.univ.filter fun v => eZ v ≠ 0) ∪ Finset.univ.filter fun v => e'Z v ≠ 0).card : ℕ) :
        ℝ) < (D : ℝ) / 2)
    (h : (gX - g'X) + (eX - e'X) ∈ C.CZ) :
    (gX - g'X) + (eX - e'X) ∈ C.CZ ⊓ dual C.CX := by sorry

end AdvFTQC.ErrorCorrection
