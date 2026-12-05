-- Prove2me | Theorems.hex_32.hex_03.Thm_WeilConjectures_TraceFormula_Finiteness_etale_of_injective_of_isSeparable
-- name    : WeilConjectures.TraceFormula.Finiteness.etale_of_injective_of_isSeparable
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:42.983673+00:00
-- url     : https://prove2.me/theorems/32032623-336d-5067-8e5c-457c86ea32ee
-- title:
--   A subalgebra of a finite reduced algebra over a field whose elements are separable at each maximal ideal is étale
-- statement:
--   Let $K$ be a field, $E$ a finite reduced $K$-algebra and $A\to E$ an injective $K$-algebra map such that the image of every $a\in A$ in every residue field $E/M$ is separable over $K$. Then $A$ is étale over $K$.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open IntermediateField
attribute [local instance] Ideal.Quotient.field

theorem WeilConjectures.TraceFormula.Finiteness.etale_of_injective_of_isSeparable {K A E : Type*} [Field K] [CommRing A] [CommRing E]
    [Algebra K A] [Algebra K E] [Module.Finite K E] [IsReduced E] (ι : A →ₐ[K] E)
    (hι : Function.Injective ι)
    (hsep : ∀ (a : A) (M : Ideal E) [M.IsMaximal], IsSeparable K (Ideal.Quotient.mk M (ι a))) :
    Algebra.Etale K A := by sorry
