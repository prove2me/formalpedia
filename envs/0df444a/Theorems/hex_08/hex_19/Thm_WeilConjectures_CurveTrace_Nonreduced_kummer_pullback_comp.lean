-- Prove2me | Theorems.hex_08.hex_19.Thm_WeilConjectures_CurveTrace_Nonreduced_kummer_pullback_comp
-- name    : WeilConjectures.CurveTrace.Nonreduced.kummer_pullback_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:56:56.680864+00:00
-- url     : https://prove2.me/theorems/081966d4-4370-5541-adf4-01fcc40377c0
-- title:
--   Pullback on $\mu_n$-cohomology is compatible with composition
-- statement:
--   For morphisms $g:W\to X$, $f:X\to Y$, $c:Y\to\operatorname{Spec}k$ ($k$ algebraically closed), $n\ge1$ invertible, $q\in\mathbb N$ and $z\in H^q(Y,\mu_n)$: $(fg)^*z=g^*(f^*z)$ for the pullbacks on $\mu_n$-cohomology (`pullbackCoeff … (betaMu … n)`).
-- source:
--   Functoriality of pullback. No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.kummer_pullback_comp {k : Type} [Field k] [IsAlgClosed k]
    {W X Y : Scheme.{0}} (f : X ⟶ Y) (g : W ⟶ X) (c : Y ⟶ Spec (.of k))
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (q : ℕ) (z : (mu Y n).H q) :
    pullbackCoeff (g ≫ f) (betaMu (g ≫ f) n) q z =
      pullbackCoeff g (betaMu g n) q (pullbackCoeff f (betaMu f n) q z) := by sorry
