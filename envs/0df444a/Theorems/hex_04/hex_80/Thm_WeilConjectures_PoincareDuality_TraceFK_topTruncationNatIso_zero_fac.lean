-- Prove2me | Theorems.hex_04.hex_80.Thm_WeilConjectures_PoincareDuality_TraceFK_topTruncationNatIso_zero_fac
-- name    : WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:10:04.328401+00:00
-- url     : https://prove2.me/theorems/04809930-25e0-5069-aa38-8a3395e8a347
-- title:
--   The top truncation in degree zero
-- statement:
--   In degree $0$, `topTruncationNatIso` is compatible with the projection $E\to\tau_{\ge0}E$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeTruncationNat

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus A)
    [∀ x, (E.obj x).IsLE 0] [∀ x, (E.obj x).IsGE 0]

theorem WeilConjectures.PoincareDuality.TraceFK.topTruncationNatIso_zero_fac (x : D) :
    (DerivedCategory.Plus.TStructure.t.truncGEπ 0).app (E.obj x) ≫
        (topTruncationNatIso E 0).hom.app x =
      (concentratedDiagramIso E 0).hom.app x := by sorry
