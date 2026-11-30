-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.advised_honest_refuter_decides_relation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:07:00.576172+00:00
-- url     : https://prove2.me/submissions/214dade7-2d78-40fd-8941-1237d5ffb552

import Theorems.hex_0a.hex_87.Thm_StudentTeacher976_Adaptivity_advised_refuters_have_superpolynomial_contract_failures

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (refuter : Word → Word → Word)
    (hRefuter : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x y,T (tup [x,y])=refuter x y)
    (hwidth : ∀ x y,(refuter x y).length=P.refutationLength.eval x.length)
    (hsound : ∀ x y,P.test x y (refuter x y) → R x y) :
    {s | ∃ x y,s=tup [x,y] ∧ R x y}∈DeltaPoly i  := by
  classical
  by_contra hNo
  obtain ⟨n,V,hn,hN,hV,hlarge⟩ := advised_refuters_have_superpolynomial_contract_failures
    i P hNo refuter hRefuter 0 0
  have hpos : 0<V.card := by simpa only [Polynomial.eval_zero] using hlarge
  obtain ⟨s,hs⟩ := Finset.card_pos.mp hpos
  obtain ⟨_,x,y,_,hbad⟩ := hV s hs
  exact hbad ⟨hwidth x y,hsound x y⟩
end
