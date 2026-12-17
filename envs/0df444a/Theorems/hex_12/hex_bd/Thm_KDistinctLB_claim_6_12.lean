-- Prove2me | Theorems.hex_12.hex_bd.Thm_KDistinctLB_claim_6_12
-- name    : KDistinctLB.claim_6_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:14.637675+00:00
-- url     : https://prove2.me/theorems/12bda956-8521-505b-a727-27399030536f
-- title:
--   Claim 6.12 — $\Xi\Psi^\partial=\Psi^\partial$ and $O\Xi=\Xi O$
-- statement:
--   For any collection $M$ of highlighted partitions with any distribution (relaxed setting) and the knowledge system of Definition 6.1,
--   $$\Xi\Psi^\partial=\Psi^\partial\qquad\text{and}\qquad O\Xi=\Xi O .$$
--
--   Differences from the source:
--   - encoding: an arbitrary working register W → W an arbitrary finite type; reason: all registers of the model are finite-dimensional
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
--   - generalization: a probability distribution on M → any real weights p_μ; reason: neither identity involves the weights
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 41, Claim 6.12

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions
import Definitions.hex_31.hex_02.Def_KDistinctLB_Highlighted

open Classical

namespace KDistinctLB

/-- **Claim 6.12** (arXiv:2604.05133v2, p. 41). For any collection `M` of highlighted partitions
with any distribution and the knowledge system of Definition 6.1: `ΞΨ^∂ = Ψ^∂` and `OΞ = ΞO`. -/
theorem claim_6_12 {n q : ℕ} [NeZero q] (Mc : Finset (HPart n))
    (hMc : ∀ μ ∈ Mc, IsHighlighted μ) (pM : Mc → ℝ) {W : Type*} [Fintype W] [DecidableEq W] :
    Xi (q := q) Mc W * (hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc) =
        (hlProblem (q := q) Mc pM).psiDel (W := W) (hlKS Mc) ∧
      (hlProblem (q := q) Mc pM).combOracleY (W := W) * Xi (q := q) Mc W =
        Xi (q := q) Mc W * (hlProblem (q := q) Mc pM).combOracleY (W := W) := by sorry

end KDistinctLB
