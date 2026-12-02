-- Prove2me | Theorems.hex_04.hex_ff.Thm_APSCounting893_Main_promised_coefficient_trailing_test_in_ch
-- name    : APSCounting893.Main.promised_coefficient_trailing_test_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:36:52.61029+00:00
-- url     : https://prove2.me/theorems/04fff0e6-a1d4-5662-9f2c-559a368c96ec
-- title:
--   A total uniform trailing test from promised coefficient-zero access
-- statement:
--   Let $D$ be a polynomial-time computable binary degree bound and let $Z$ be any total language in the Counting Hierarchy. There is one total language $L$ in the Counting Hierarchy with the following property. For every input word $x$, every commutative coefficient ring $K$ and every $p\in K[\epsilon,w,t,T]$, if $\deg p\le D(x)$ and $Z$ agrees with the coefficient-zero predicate of $p$ on the coefficient queries carrying $x$, then
--   $$
--   L(x)\iff\bigl(\mathrm{TC}_t\mathrm{TC}_w\mathrm{TC}_{\epsilon}p\bigr)(0,0,0,0)=0.
--   $$
--   The answers of $Z$ at other inputs are unrestricted. The polynomial may be zero, and neither its coefficients nor its ring are required in expanded input form. This interface supports the semantic promises of arithmetic-circuit inputs while keeping one fixed counting-level language.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Lemma 6.5 and the coefficient-zero construction in its proof, printed p. 26, applied to promised circuit inputs in Theorem 1.3 and Remarks 1.4–1.6; finite-field extension in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.promised_coefficient_trailing_test_in_ch (D : Word → ℕ)
    (hD : ComputableTidilyInPolyTime D encBits encNat) (Z : Language) (hZ : InCountingHierarchy Z) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (x : Word) (K : Type) [CommRing K] (p : MvPolynomial (Fin 4) K),
        p.totalDegree≤D x →
        (∀ e,Z (coefficientQuery x e .numerator 0) ↔ p.coeff e=0) →
        (L x ↔ MvPolynomial.eval (fun _ => (0:K)) (nestedTrailing [0,1,2] p)=0) := by sorry
