-- Prove2me | Theorems.hex_3e.hex_52.Thm_APSCounting893_Main_dominant_generic_fiber_dimension
-- name    : APSCounting893.Main.dominant_generic_fiber_dimension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:04:20.328838+00:00
-- url     : https://prove2.me/theorems/3e52ff46-57b3-5418-b61a-0b5bb7684283
-- title:
--   The actual generic-fiber dimension equation in arbitrary characteristic
-- statement:
--   Let k be any field, and let B and A be finitely generated integral k-algebras with a compatible injective coefficient map $B\hookrightarrow A$. Put $L=\operatorname{Frac}(B)$. The actual generic-fiber algebra satisfies
--   $$
--   \dim(L\otimes_B A)+\dim B=\dim A.
--   $$
--   The tensor ring is the localization of A at the images of the nonzero elements of B. This dimension equation holds without a separability assumption or a restriction on the characteristic. For the injective map from the image coordinate algebra into the input polynomial algebra, it supplies the generic-fiber dimension subtraction used in Remark 6.7.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, first bullet (generic-fiber dimension subtraction). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The algebraic proof uses the actual localization generic fiber, Stacks Project Tag 00P0, Lemma 10.116.1 (dimension equals function-field transcendence degree), https://stacks.math.columbia.edu/tag/00P0, and Tag 030H, Lemma 9.26.5 (transcendence-degree tower formula), https://stacks.math.columbia.edu/tag/030H.

import Mathlib
set_option autoImplicit false
open scoped TensorProduct
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.dominant_generic_fiber_dimension (k B A : Type)
    [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra B A] [IsScalarTower k B A] (hBA : Function.Injective (algebraMap B A)) :
    ringKrullDim (FractionRing B ⊗[B] A)+ringKrullDim B=ringKrullDim A := by sorry
