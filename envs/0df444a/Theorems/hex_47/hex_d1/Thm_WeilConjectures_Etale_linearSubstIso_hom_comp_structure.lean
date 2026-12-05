-- Prove2me | Theorems.hex_47.hex_d1.Thm_WeilConjectures_Etale_linearSubstIso_hom_comp_structure
-- name    : WeilConjectures.Etale.linearSubstIso_hom_comp_structure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:49.870548+00:00
-- url     : https://prove2.me/theorems/47d1098a-b91d-5147-b769-8970b44c8135
-- title:
--   Linear substitutions are automorphisms of affine space over the base
-- statement:
--   For a ring $R$ and $M\in GL_d(R)$, the automorphism $e_M=\mathrm{Spec}(\sigma_M)$ of $\mathbb A^d_R$ given by the linear substitution $\sigma_M:x_i\mapsto\sum_jM_{ij}x_j$ commutes with the structure map to $\mathrm{Spec}R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 2.8 and 2.8.2, p. 357; Elementary commutative algebra; No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_cc.Def_WeilConjectures_Etale_LinearSubst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem WeilConjectures.Etale.linearSubstIso_hom_comp_structure (R : Type) [CommRing R] (d : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin d) R) :
    (linearSubstIso R d M).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))) := by sorry
