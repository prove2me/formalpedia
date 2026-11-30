-- Prove2me | Theorems.hex_3a.hex_e5.Thm_APSCounting893_Main_specialized_resultant_input_coefficients
-- name    : APSCounting893.Main.specialized_resultant_input_coefficients
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:23:36.936534+00:00
-- url     : https://prove2.me/theorems/3ae51a21-0c22-5d90-9c53-f36105a186e7
-- title:
--   Actual specialized input-form coefficients for the sampled resultant
-- statement:
--   Let $F=(f_0,\ldots,f_n)$ be a polynomial map over a commutative ring, with projection coefficients $c$, direction coefficients $\alpha$, separating coefficients $\lambda$ and prescribed homogenizing degrees $d_i$. Specialize the four auxiliary parameters $(\epsilon,w,t,T)$ to values $(v_0,v_1,v_2,v_3)$.
--
--   Every coefficient of the actual perturbed homogeneous graph and line equations is given by the original graph or line coefficient, with its homogenizing-coordinate exponent test, plus the perturbation term
--   $$[Z^a]\widehat G_i=[Z^a]G_i+v_0\,\mathbf1_{a=d_i\mathbf e_i}.$$
--   The original graph coefficient is the indicated output-coordinate monomial coefficient minus the requested coefficient of $f_j$ when all output exponents are zero. The line coefficient is the indicated output monomial coefficient minus $c_j$ times the last-output monomial coefficient and minus the constant $\alpha_jv_2$.
--
--   The actual specialized separating form has the complete coefficient identity
--   $$[Z^a]H=v_3\mathbf1_{a=2\mathbf e_0}-\sum_j\lambda_j\mathbf1_{a=\mathbf e_0+\mathbf e_{Y_j}}+\sum_{i=1}^Nv_1^i\mathbf1_{a=2\mathbf e_i}.$$
--
--   These formulas retain every perturbation and auxiliary-parameter term. They provide direct coefficient computations from original circuit coefficients and sampled scalars, including all zero and overlapping monomial cases.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Equations (4.1) and (4.4), printed pp. 16, 20, and Equations (5.2)–(5.3), printed p. 21; Section 6.1, specialization and implicit coefficient access for those actual forms. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The displayed coefficient identities are the direct coefficient expansion of these equations.

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.specialized_resultant_input_coefficients {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) (v : Fin 4 → K) :
    (∀ (i : Fin (n+(n+1))) (a : Fin (n+(n+1)+1) →₀ ℕ)
      (b : Fin (n+(n+1)) →₀ ℕ) (e : Fin n →₀ ℕ)
      (hb : ∀ j,b j=a j.succ) (he : ∀ j,e j=b (j.castAdd (n+1))),
      (MvPolynomial.map (MvPolynomial.eval v) (auxiliaryPerturbedEquation F c alpha degrees i)).coeff a=
        (if a 0=degrees i-b.sum (fun _ k=>k) then
          Fin.addCases
            (fun j : Fin (n+1)=>
              (if Finsupp.single (j.natAdd n) 1=b then 1 else 0)-
              (if ∀ k : Fin (n+1),b (k.natAdd n)=0 then (F j).coeff e else 0))
            (fun j : Fin n=>
              (if Finsupp.single (j.castSucc.natAdd n) 1=b then 1 else 0)-
              (if Finsupp.single ((Fin.last n).natAdd n) 1=b then c j else 0)-
              (if 0=b then alpha j*v 2 else 0))
            (Fin.cast (Nat.add_comm _ _) i)
          else 0)+
        (if Finsupp.single i.succ (degrees i)=a then v 0 else 0)) ∧
    (∀ a : Fin (n+(n+1)+1) →₀ ℕ,
      (MvPolynomial.map (MvPolynomial.eval v) (auxiliaryHForm lambda)).coeff a=
        (if Finsupp.single 0 2=a then v 3 else 0)-
        (∑ j : Fin (n+1),
          if Finsupp.single 0 1+Finsupp.single (j.natAdd n).succ 1=a then lambda j else 0)+
        (∑ j : Fin (n+(n+1)),
          if Finsupp.single j.succ 2=a then v 1^(j.val+1) else 0)) := by sorry
