-- Prove2me | Theorems.hex_46.hex_32.Thm_CurveSymmetry_quad_unramified_D_uniformizer
-- name    : CurveSymmetry.quad_unramified_D_uniformizer
-- status  : Proved
-- author  : @carlok
-- created : 2026-10-07T12:44:24.746017+00:00
-- url     : https://prove2.me/theorems/463224dc-937e-47e1-9687-5c059c056887
-- title:
--   The coordinate $t-c$ of the double cover $w^2=h(t)$ has differential $dt$
-- statement:
--   Let $h\in\mathbb C[t]$ be a squarefree polynomial such that $W^2-h$ is irreducible in $\mathbb C(t)[W]$. Let $K=\mathbb C(t)[W]/(W^2-h)$ be the function field of the double cover $w^2=h(t)$, where $t$ and $w$ denote the classes of $t$ and $W$, and let $A=\mathbb C[t][W]/(W^2-h)$ be its coordinate ring, viewed inside $K$. For a point $(c,d)\in\mathbb C^2$ of the cover, $d^2=h(c)$, let $\mathfrak m_{(c,d)}\subset A$ be the kernel of the evaluation $A\to\mathbb C$, $t\mapsto c$, $w\mapsto d$, and let $\mathcal O_{(c,d)}=A_{\mathfrak m_{(c,d)}}\subset K$ be the local ring at $(c,d)$, the valuation ring of the point place $(c,d)$ of $K$; it is a discrete valuation ring with maximal ideal $\mathfrak m_{(c,d)}\mathcal O_{(c,d)}$. A *uniformizer* is an element of $\mathcal O_{(c,d)}$ generating this maximal ideal. Write $\Omega_{K/\mathbb C}$ for the $K$-vector space of Kähler differentials of $K$ over $\mathbb C$ and $dx$ for the differential of $x\in K$.
--
--   Let $(c,d)\in\mathbb C^2$ with $d^2=h(c)$; no condition on $h(c)$ is imposed. Then the image of $t-c\in A$ in $\mathcal O_{(c,d)}\subset K$ has differential $dt$:
--   $$d(t-c)=dt\quad\text{in }\Omega_{K/\mathbb C}.$$
--
--   Combined with the fact that $t-c$ is a uniformizer when $h(c)\ne0$, this shows that $dt$ is the differential of a uniformizer at the unramified point places, i.e. $dt$ has order zero there. It is used for the regularity criterion of $f\,dt$ at those places; in this way it enters the formal proof of the genus clause of Lemma 4 of the note (the normalization of $V_\alpha$ has genus $m$) and, through the case $m=2$, of Remark 5.
--
--   **Formalization Note**: the hypotheses that $h$ is squarefree and that $W^2-h$ is irreducible are `Fact` instances, and $d^2=h(c)$ is an explicit hypothesis. $\mathcal O_{(c,d)}$ is a subalgebra of $K$: the localization of $A$ at the kernel of the evaluation map.
-- source:
--   C. Perassi, Sharp symmetry bounds for real algebraic curves (note): lemma of the formalization, for Lemma 4, pp. 3-4, https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/sharp_symmetry_bounds.pdf. Lean: https://github.com/carlok/curve-symmetry-lean/blob/d99bc17a1c397956c05d7417de50f9beed56580f/lean/PlaceUniformizers.lean (C. Perassi)

import Definitions.hex_15.hex_a4.Def_CurveSymmetry_01_RealLoci
import Definitions.hex_26.hex_e6.Def_CurveSymmetry_02_FamilyBasics
import Definitions.hex_2c.hex_10.Def_CurveSymmetry_03_IsometriesAndCharts
import Definitions.hex_47.hex_7a.Def_CurveSymmetry_05_FamilyFunctionField
import Definitions.hex_bf.hex_43.Def_CurveSymmetry_06_QuadraticRing
import Definitions.hex_3f.hex_e7.Def_CurveSymmetry_07_Places
import Definitions.hex_22.hex_1a.Def_CurveSymmetry_08_Differentials
import Definitions.hex_c9.hex_7a.Def_CurveSymmetry_09_Genus
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic

open CurveSymmetry
set_option autoImplicit false
open Polynomial
variable (h : ℂ[X]) [Fact (Squarefree h)] [Fact (Irreducible (quadRat h))]
  (c d : ℂ) (hd : d ^ 2 = h.eval c)

theorem CurveSymmetry.quad_unramified_D_uniformizer :
    KaehlerDifferential.D ℂ (QuadField h)
        ((algebraMap (QuadRing h) (quadLocalRing h c d hd) (quadShift h c) :
          quadLocalRing h c d hd) : QuadField h) =
      KaehlerDifferential.D ℂ (QuadField h) (quadT h) := by sorry
