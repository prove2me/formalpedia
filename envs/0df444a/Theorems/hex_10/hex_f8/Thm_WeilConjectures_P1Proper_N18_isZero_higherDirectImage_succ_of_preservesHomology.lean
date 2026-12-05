-- Prove2me | Theorems.hex_10.hex_f8.Thm_WeilConjectures_P1Proper_N18_isZero_higherDirectImage_succ_of_preservesHomology
-- name    : WeilConjectures.P1Proper.N18.isZero_higherDirectImage_succ_of_preservesHomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:07:09.486738+00:00
-- url     : https://prove2.me/theorems/10f8230c-99ef-5109-87a4-a3a172d94d27
-- title:
--   An exact direct image has vanishing higher direct images
-- statement:
--   If $f_*:\mathrm{Ab}(Y_{\mathrm{et}})\to\mathrm{Ab}(X_{\mathrm{et}})$ is exact, then $R^{n+1}f_*G=0$ for every abelian sheaf $G$ and $n\in\mathbb N$.
-- source:
--   Standard fact on right derived functors (an exact functor has vanishing higher derived functors), proved directly in this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_f3.Def_WeilConjectures_Etale_FinitePushforwardExact
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X)

theorem WeilConjectures.P1Proper.N18.isZero_higherDirectImage_succ_of_preservesHomology
    [(smallEtalePushforward f).PreservesHomology] (G : SmallEtaleAbelianSheaf Y) (n : ℕ) :
    IsZero ((higherDirectImage f (n + 1)).obj G) := by sorry
