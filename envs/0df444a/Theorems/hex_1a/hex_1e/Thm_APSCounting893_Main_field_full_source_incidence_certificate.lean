-- Prove2me | Theorems.hex_1a.hex_1e.Thm_APSCounting893_Main_field_full_source_incidence_certificate
-- name    : APSCounting893.Main.field_full_source_incidence_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:14:51.981935+00:00
-- url     : https://prove2.me/theorems/1a1e1f59-3451-5528-a206-4b70956934d2
-- title:
--   A bounded incidence certificate over the original coefficient field, valid after every field embedding
-- statement:
--   Let $K$ be any field, including a finite field, and let $F=(F_0,\ldots,F_m)$ be polynomials in $r$ variables of degree at most $d\ge1$. Suppose the output algebra $K[F]$ has Krull dimension $r$. Suppose a polynomial relation $p(F)=0$ satisfies $p(0)\ne0$, and choose an index $j$ with $F_j\ne0$.
--
--   There is a nonzero polynomial $q\in K[A]$, in an $(r+1)\times(m+1)$ matrix of variables, with
--   $$
--   \deg q\le(r+1)d^r,
--   $$
--   which has the following identity after every field embedding $\phi:K\hookrightarrow L$. For every $s\in L$, $x\in L^r$ and matrix $B$, put $z=sF_\phi(x)$ and
--   $$
--   A_{i\ell}=z_jB_{i\ell}-\left(\sum_t z_tB_{it}\right)\mathbf1_{\ell=j}.
--   $$
--   Then
--   $$
--   q_\phi(A)=0.
--   $$
--   The certificate is defined over the original field, and its identity persists under all field extensions. This makes the incidence degree bound usable with formal transcendental projection parameters even in small positive characteristic.
-- source:
--   Derived field-descent form of the incidence argument for Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.13 (printed p. 14), using the annihilator characterization of Theorem 3.11 (printed p. 13) and the field extension of Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Mathlib
set_option autoImplicit false

theorem APSCounting893.Main.field_full_source_incidence_certificate
    {K : Type} [Field K] {r m : ℕ} (F : Fin (m+1) → MvPolynomial (Fin r) K)
    (hdim : ringKrullDim (Algebra.adjoin K (Set.range F))=((r:ℕ∞):WithBot ℕ∞))
    (p : MvPolynomial (Fin (m+1)) K) (hp : MvPolynomial.aeval F p=0)
    (hp0 : MvPolynomial.eval (0 : Fin (m+1) → K) p≠0)
    (j : Fin (m+1)) (hj : F j≠0)
    (d : ℕ) (hd : 0<d) (hdeg : ∀ i,(F i).totalDegree≤d) :
    ∃ q : MvPolynomial (Fin (r+1) × Fin (m+1)) K,
      q≠0 ∧ q.totalDegree≤(r+1)*d^r ∧
      ∀ (L : Type) [Field L] (phi : K →+* L) (s : L) (x : Fin r → L)
        (B : Fin (r+1) × Fin (m+1) → L),
        let z : Fin (m+1) → L := fun i => s*MvPolynomial.eval x (MvPolynomial.map phi (F i))
        MvPolynomial.eval (fun a : Fin (r+1) × Fin (m+1) =>
          z j*B a-(∑ t : Fin (m+1),z t*B (a.1,t))*(if a.2=j then 1 else 0))
          (MvPolynomial.map phi q)=0 := by sorry
