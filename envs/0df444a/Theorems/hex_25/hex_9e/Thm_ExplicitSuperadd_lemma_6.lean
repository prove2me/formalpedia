-- Prove2me | Theorems.hex_25.hex_9e.Thm_ExplicitSuperadd_lemma_6
-- name    : ExplicitSuperadd.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:44.430724+00:00
-- url     : https://prove2.me/theorems/259e2342-4079-565c-b8ac-737191239b6f
-- title:
--   Lemma 6: $\operatorname{Tr}A(W)^{2L}/n\le(\Delta_r^{2L}+\frac{B_L}{Q}[k(k-1)]^L)\|W\|_2^{2L}$ for the tensor adder family
-- statement:
--   Let $M\ge2$, $Q=2^q$, $r\ge1$, $L\ge1$ and $Q>B_L=(4M-1)^{4L}+1$. Set $k=M^r$, $n=Q^{2r}$, $\Delta_r=\sqrt{(M+9)^r-M^r}$, and $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$ for $I=(i_1,\dots,i_r)\in[M]^r$. For every zero-diagonal Hermitian $W\in M_k(\mathbb C)$, with $A(W)=\sum_{I\ne J}W_{IJ}U_I^\dagger U_J$,
--
--   $$\frac{\operatorname{Tr}A(W)^{2L}}{n}\le\Big(\Delta_r^{2L}+\frac{B_L}{Q}[k(k-1)]^L\Big)\|W\|_2^{2L}.\qquad(58)$$
--
--   Differences from the source:
--   - encoding: I ∈ [M]^r, ℂ^n = (ℂ^Q ⊗ ℂ^Q)^{⊗r} → I : Fin r → Fin M; ℂ^n indexed by Fin r → ZMod Q × ZMod Q; reason: relabelling only; the cardinalities are k = M^r and n = Q^{2r}
--   - encoding: Tr A(W)^{2L} → Re Tr A(W)^{2L}; reason: A(W) is Hermitian, so the trace of its even power is real
--   - encoding: standing q ≥ 1 → not stated; reason: implied by 2^q = Q > B_L ≥ 2
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Lemma 6, p. 9 (PDF 14)

import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Lemma 6, arXiv:2609.26743v2, Supplement p. 9 (PDF 14).
Let `M ≥ 2`, `Q = 2^q`, `r ≥ 1`, `L ≥ 1` and `Q > B_L`. Set `k = M^r`, `n = Q^{2r}`,
`Δ_r = √((M+9)^r − M^r)`, and `U_I = T_{i_1} ⊗ ⋯ ⊗ T_{i_r}`, `I ∈ [M]^r`. For every zero-diagonal
Hermitian `W ∈ M_k(ℂ)`, `Tr A(W)^{2L} / n ≤ (Δ_r^{2L} + (B_L/Q) [k(k−1)]^L) ‖W‖₂^{2L}` (58). -/
theorem lemma_6 (M q r L : ℕ) (hM : 2 ≤ M) (hr : 1 ≤ r) (hL : 1 ≤ L) (hQ : BL M L < 2 ^ q)
    (W : Matrix (Fin r → Fin M) (Fin r → Fin M) ℂ) (hW : IsZeroDiagHerm W) :
    ((opA (Uadd (2 ^ q) M r) W) ^ (2 * L)).trace.re / ((2 : ℝ) ^ q) ^ (2 * r) ≤
      (DeltaR M r ^ (2 * L) +
          (BL M L : ℝ) / (2 : ℝ) ^ q * ((M : ℝ) ^ r * ((M : ℝ) ^ r - 1)) ^ L) *
        hsNorm W ^ (2 * L) := by sorry

end ExplicitSuperadd
