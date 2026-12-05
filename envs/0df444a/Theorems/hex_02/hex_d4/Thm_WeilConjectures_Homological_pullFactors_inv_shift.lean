-- Prove2me | Theorems.hex_02.hex_d4.Thm_WeilConjectures_Homological_pullFactors_inv_shift
-- name    : WeilConjectures.Homological.pullFactors_inv_shift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:10:03.537991+00:00
-- url     : https://prove2.me/theorems/02d45d1d-f7dc-5298-a033-c3f8d250ddc1
-- title:
--   The factorization of $L^+$ through $K^+$ commutes with shifts
-- statement:
--   For additive $P$, exact $L$ and $K\in K^+$, the factorization isomorphisms of $L^+$ through the localization, at $P(K[1])$ and $P(K)$, are compatible with the commutation of the functors with shifts.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5.1), p. 22 ($\Delta$-functors out of a derived category are determined by their composite with the localization). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.TraceFormula.Additivity (pullPlus pullFactors Fh)
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]
variable [HasDerivedCategory A] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives A]
  (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive] [PreservesFiniteLimits L]
  [PreservesFiniteColimits L]
omit [HasDerivedCategory A] [EnoughInjectives A]

theorem WeilConjectures.Homological.pullFactors_inv_shift (K : HomotopyCategory.Plus A) :
    (pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj (K⟦(1 : ℤ)⟧)) ≫
        (pullPlus L).map (((Fh P).commShiftIso (1 : ℤ)).hom.app K) ≫
        ((pullPlus L).commShiftIso (1 : ℤ)).hom.app
          (DerivedCategory.Plus.Qh.obj (P.mapHomotopyCategoryPlus.obj K)) =
      ((Fh (P ⋙ L)).commShiftIso (1 : ℤ)).hom.app K ≫
        ((pullFactors L).inv.app (P.mapHomotopyCategoryPlus.obj K))⟦(1 : ℤ)⟧' := by sorry
