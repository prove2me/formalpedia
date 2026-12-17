-- Prove2me | Theorems.hex_04.hex_15.Thm_RealQT_corollary_A_11
-- name    : RealQT.corollary_A_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:15.735968+00:00
-- url     : https://prove2.me/theorems/0415bd47-b43d-5090-a491-557d0621170f
-- title:
--   Corollary A.11 — mixed-product and trace rules for R-products on special symmetric images
-- statement:
--   For all $j,k\ge1$:
--
--   $$
--   \big(\bar\Gamma^{(j)}\{A\}\otimes_R\bar\Gamma^{(k)}\{B\}\big)\big(\bar\Gamma^{(j)}\{A'\}\otimes_R\bar\Gamma^{(k)}\{B'\}\big)=\big(\bar\Gamma^{(j)}\{A\}\bar\Gamma^{(j)}\{A'\}\big)\otimes_R\big(\bar\Gamma^{(k)}\{B\}\bar\Gamma^{(k)}\{B'\}\big)
--   $$
--
--   for all complex $A,A',B,B'$, and
--
--   $$
--   \operatorname{tr}\big[\bar\Gamma^{(j)}\{A\}\otimes_R\bar\Gamma^{(k)}\{B\}\big]=\tfrac12\operatorname{tr}\bar\Gamma^{(j)}\{A\}\,\operatorname{tr}\bar\Gamma^{(k)}\{B\}
--   $$
--
--   for Hermitian $A,B$. On images of $\bar\Gamma$ the R-product behaves like a tensor product.
--
--   Differences from the source:
--   - reading: "When acting on $n$-fold special symmetric matrices" (heading) with $\bar\Gamma^{(j)}\{A\},\bar\Gamma^{(k)}\{B\}$ for $A,B$ complex → (34b) for Hermitian $A,B$; reason: a $\bar\Gamma^{(n)}$-image is special symmetric (symmetric) exactly when its preimage is Hermitian, so the heading's class is the images of Hermitian matrices; without the heading (34b) fails ($A=B=i\cdot1$, $d_A=d_B=1$, $j=1,k=2$: $-2$ vs $0$)
--   - generalization: (34a) under the heading's special-symmetric restriction → (34a) for all complex $A,A',B,B'$; reason: (34a) is Proposition A.10 combined with the $\ast$-homomorphism property and holds for every preimage; it specialises to Hermitian preimages
--   - reading: $\forall j,k\le n: j+k=n$ → all $j,k\ge1$ (with $n=j+k$); reason: the same statement; the $0$-fold representation is undefined
--   - encoding: $\cong$ (phase factors moved to the left) → equality in the phase-left layout, rows indexed by $\{0,1\}^n\times\iota$; reason: the source's identification made explicit
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 30 (PDF p. 30), Corollary A.11, eqs. (34a)–(34b)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_60.hex_39.Def_RealQT_rprod

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary A.11** (eqs. (34a)–(34b), p. 30; (34b) on the heading's special symmetric images, i.e. Hermitian preimages). For `j, k ≥ 1`:
(34a) `(Γ̄⁽ʲ⁾{A} ⊗_R Γ̄⁽ᵏ⁾{B})(Γ̄⁽ʲ⁾{A'} ⊗_R Γ̄⁽ᵏ⁾{B'}) = (Γ̄⁽ʲ⁾{A}Γ̄⁽ʲ⁾{A'}) ⊗_R (Γ̄⁽ᵏ⁾{B}Γ̄⁽ᵏ⁾{B'})` for all
complex `A, A', B, B'`; (34b) `tr[Γ̄⁽ʲ⁾{A} ⊗_R Γ̄⁽ᵏ⁾{B}] = ½ tr Γ̄⁽ʲ⁾{A} · tr Γ̄⁽ᵏ⁾{B}` for Hermitian
`A, B`. -/
theorem corollary_A_11 (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] :
    (∀ (A A' : Matrix ιA ιA ℂ) (B B' : Matrix ιB ιB ℂ),
      rprod (nGamma j A) (nGamma k B) * rprod (nGamma j A') (nGamma k B') =
        rprod (nGamma j A * nGamma j A') (nGamma k B * nGamma k B')) ∧
    (∀ (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ), A.IsHermitian → B.IsHermitian →
      (rprod (nGamma j A) (nGamma k B)).trace =
        (1 / 2 : ℝ) * (nGamma j A).trace * (nGamma k B).trace) := by sorry

end RealQT
