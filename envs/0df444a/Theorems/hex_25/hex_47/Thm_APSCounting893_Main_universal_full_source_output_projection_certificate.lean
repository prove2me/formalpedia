-- Prove2me | Theorems.hex_25.hex_47.Thm_APSCounting893_Main_universal_full_source_output_projection_certificate
-- name    : APSCounting893.Main.universal_full_source_output_projection_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:21:35.520755+00:00
-- url     : https://prove2.me/theorems/25473aa1-a9e9-5b6b-bbec-a80ce85c10f0
-- title:
--   One bounded output-projection certificate over the coefficient field for all algebraically closed extensions
-- statement:
--   Let $K$ be any field, let $F:K^r\to K^{m+1}$ be polynomial, and suppose that the output algebra $K[F]$ has Krull dimension $r$. Let $d\ge1$ bound the output degrees. There is a nonzero polynomial $q$ over $K$ in the entries of an $(r+1)\times(m+2)$ matrix, of degree at most
--   $$
--   (r+1)d^r,
--   $$
--   with the following universal property. For every algebraically closed field $L$, every field embedding $\phi:K\hookrightarrow L$ and every matrix $A$ with $q_\phi(A)\ne0$, use the last $m+1$ columns to form
--   $$
--   H_i=\sum_{j=0}^m A_{i,j+1}(F_j)_\phi.
--   $$
--   Then
--   $$
--   \dim\overline{\operatorname{im}H}=r,\qquad
--   0\in\overline{\operatorname{im}F_\phi}\iff0\in\overline{\operatorname{im}H}.
--   $$
--   The first matrix column is auxiliary and contributes no term to $H$. Its presence allows one certificate formulation to cover both APS cases over finite coefficient fields. The same certificate, defined over $K$, works in every algebraically closed extension.
-- source:
--   Derived universal coefficient-field form of Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.13 (printed p. 14), Theorem 3.11 (printed p. 13), and Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.universal_full_source_output_projection_certificate
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (d : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin ((m+1)+1)) K,
      q≠0 ∧ q.totalDegree≤(r+1)*d^r ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (phi : K →+* L)
        (A : Fin (r+1) × Fin ((m+1)+1) → L),MvPolynomial.eval₂ phi A q≠0 →
        RSCapacity.algDim (imageClosure (fun i : Fin (r+1) =>
          ∑ t : Fin (m+1),MvPolynomial.C (A (i,t.succ))*MvPolynomial.map phi (F t)))=((r:ℕ∞):WithBot ℕ∞) ∧
        ((0 : Affine L (m+1))∈imageClosure (fun t => MvPolynomial.map phi (F t)) ↔
          (0 : Affine L (r+1))∈imageClosure (fun i =>
            ∑ t : Fin (m+1),MvPolynomial.C (A (i,t.succ))*MvPolynomial.map phi (F t))) := by sorry
