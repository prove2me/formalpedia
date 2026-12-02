-- Prove2me | Theorems.hex_18.hex_18.Thm_APSCounting893_Main_kronecker_nested_trailing_zero_test_any_field
-- name    : APSCounting893.Main.kronecker_nested_trailing_zero_test_any_field
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T11:36:58.201144+00:00
-- url     : https://prove2.me/theorems/1818dcef-aec4-5e33-87be-bbce5eb8db7d
-- title:
--   Deterministic Kronecker trailing-zero equivalence over every field, including finite fields
-- statement:
--   Let $K$ be any field and let $R(\Theta,x_1,\ldots,x_k,T)$ be a nonzero polynomial of total degree at most $D$. Choose $B>D$ and specialize $\Theta_i=u^{B^i}$. Denote this substitution by $\chi$. Then
--   $$
--   \left.(\mathrm{TC}_{x_k}\cdots\mathrm{TC}_{x_1}\chi R)\right|_{x_1=\cdots=x_k=T=0}=0
--   \iff
--   \left.(\mathrm{TC}_{x_k}\cdots\mathrm{TC}_{x_1}R)\right|_{x_1=\cdots=x_k=T=0}=0.
--   $$
--   The left zero is in $K[u]$ and the right zero is in $K[\Theta]$. The coefficient field may be finite; no characteristic or cardinality hypothesis is imposed.
--
--   This is the coefficient-field descent form of the deterministic stability test. It allows an original polynomial parameter to be packed jointly with auxiliary resultant parameters while retaining an exact zero-test answer.
-- source:
--   Derived deterministic specialization and coefficient-field descent for Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 6.2 (printed pp. 24–25), Lemma 6.5 (printed pp. 25–26), and Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.kronecker_nested_trailing_zero_test_any_field
    (K : Type) [Field K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
            (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)) R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by sorry
