-- Prove2me | Theorems.hex_30.hex_76.Thm_KDistinctLB_proposition_4_5
-- name    : KDistinctLB.proposition_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:27.809764+00:00
-- url     : https://prove2.me/theorems/3076da8c-b18c-5e94-997c-cbd86a7d314a
-- title:
--   Proposition 4.5 — the relaxed transfer operator in Fourier bases, $|\hat\sigma\rangle\mapsto|\mu,\hat\tau\rangle$
-- statement:
--   In the relaxed Equal Element Problem, for a type $\mu$ (of positive probability) and every $\sigma\in\mathbb Z_q^n$,
--   $$\Upsilon_\mu|\hat\sigma\rangle=|\mu,\hat\tau\rangle,\qquad \tau(B)=\sum_{i\in B}\sigma(i)\ \text{for all blocks } B\in\mu. \tag{4.6}$$
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - generalization: the types M are partitions of [n] → the types M carry a map part : M → partitions; reason: an injective map is the paper's setting; the same statement covers highlighted partitions (Section 6), whose underlying partitions repeat
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 27, Proposition 4.5

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

namespace KDistinctLB

/-- **Proposition 4.5** (Transfer Operators; arXiv:2604.05133v2, p. 27, Eq. (4.6)). In the relaxed
Equal Element Problem, for a partition `μ` (of positive probability) the transfer operator
`Υ_μ : X → Y_μ` maps `|σ̂⟩_X ↦ |μ, τ̂⟩_Y` with `τ(B) = Σ_{i∈B} σ(i)` for all `B ∈ μ`. -/
theorem proposition_4_5 {n q : ℕ} [NeZero q] {M R : Type*} [Fintype M]
    [Fintype R] (part : M → Setoid (Fin n)) (pM : M → ℝ) (correct : M → R → Prop) (μ : M)
    (hμ : 0 < pM μ) (σ : Inp n q) :
    app ((relaxedProblem (q := q) part pM correct).UpsT μ) (fourier σ) =
      relaxedFourier part μ (tauOf (part μ) σ) := by sorry

end KDistinctLB
