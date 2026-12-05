-- Prove2me | Theorems.hex_18.hex_0d.Thm_WeilConjectures_CurveTrace_Nonreduced_fibreWeight_eq_geometric_stalk_length
-- name    : WeilConjectures.CurveTrace.Nonreduced.fibreWeight_eq_geometric_stalk_length
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:34.727992+00:00
-- url     : https://prove2.me/theorems/180d69be-9d69-557f-9ab3-db2f534bf38b
-- title:
--   The weight of the finite trace is the length of the geometric fibre
-- statement:
--   Let $f:X\to Y$ be finite, $K$ algebraically closed, $s:\operatorname{Spec}K\to Y$ and $t$ a point of the geometric fibre of $f$ over $s$. The weight of $t$ in the finite trace (`fibreWeight f s t`) equals the length of the local ring of $X\times_Y\operatorname{Spec}K$ at the point corresponding to $t$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3.1, p. 264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_ef.Def_WeilConjectures_Etale_TraceFlatFibreRank
import Definitions.hex_0d.hex_17.Def_WeilConjectures_Etale_TraceFlatIntrinsic
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

open WeilConjectures WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat

theorem WeilConjectures.CurveTrace.Nonreduced.fibreWeight_eq_geometric_stalk_length
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
    {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ Y) (t : FibPt f s) :
    let x : ↥(pullback f s) := (geometricLift f s t ≫ (pullbackSymmetry s f).hom) default
    fibreWeight f s t =
      (Module.length ((pullback f s).presheaf.stalk x) ((pullback f s).presheaf.stalk x)).toNat := by sorry
