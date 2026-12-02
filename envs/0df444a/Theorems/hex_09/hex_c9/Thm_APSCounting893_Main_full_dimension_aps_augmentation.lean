-- Prove2me | Theorems.hex_09.hex_c9.Thm_APSCounting893_Main_full_dimension_aps_augmentation
-- name    : APSCounting893.Main.full_dimension_aps_augmentation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:30:52.396798+00:00
-- url     : https://prove2.me/theorems/09c9ccff-efd8-516c-bafa-90043ca741b2
-- title:
--   An APS-preserving augmentation with full image dimension over every field
-- statement:
--   Let $k$ be any field and let $F:k^n\to k^m$ be a polynomial map. Introduce one input coordinate $t$ and define
--   $$
--   G(t,x)=(F(x),t,tx_1,\ldots,tx_n).
--   $$
--   Over the actual algebraic closure of $k$, write $Y_F$ and $Y_G$ for the respective Zariski image closures. Then
--   $$
--   (0\in Y_G\iff0\in Y_F)\quad\text{and}\quad\dim Y_G=n+1.
--   $$
--   There are no characteristic or separability restrictions, and zero input or output dimensions are allowed. This derived construction combines the source's annihilator characterization of APS with its fiber-dimension principle. It provides an APS instance whose image dimension is known from its number of inputs.
-- source:
--   Derived construction using Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.11 (printed p. 13) and Theorem 3.4 (printed p. 12); intended for the reduced setting of Theorem 3.13 (printed p. 14). The augmentation is a derived lemma, not a separately stated theorem of the source. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.full_dimension_aps_augmentation (k : Type) [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    let G : Fin (m+(n+1)) → MvPolynomial (Fin (n+1)) k :=
      Fin.addCases (fun j => MvPolynomial.rename Fin.succ (F j))
        (Fin.cases (MvPolynomial.X 0) (fun i => MvPolynomial.X 0*MvPolynomial.X i.succ))
    (((0 : Affine (AlgebraicClosure k) (m+(n+1)))∈imageClosure
        (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (G j))) ↔
      ((0 : Affine (AlgebraicClosure k) m)∈imageClosure
        (fun j => MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (F j)))) ∧
      RSCapacity.algDim (imageClosure (fun j =>
        MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (G j)))=((n+1 : ℕ∞) : WithBot ℕ∞) := by sorry
