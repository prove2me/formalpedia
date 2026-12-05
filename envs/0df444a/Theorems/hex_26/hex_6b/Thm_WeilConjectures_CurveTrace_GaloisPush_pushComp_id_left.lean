-- Prove2me | Theorems.hex_26.hex_6b.Thm_WeilConjectures_CurveTrace_GaloisPush_pushComp_id_left
-- name    : WeilConjectures.CurveTrace.GaloisPush.pushComp_id_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:42.235928+00:00
-- url     : https://prove2.me/theorems/266b68a0-d271-5b7f-a760-18e2224dc4fe
-- title:
--   The composition isomorphism of pushforwards with an identity on the left
-- statement:
--   For $f:X\to Y$ (universe $0$) and $H$ on $X_{ét}$, the isomorphism $(f\circ\mathrm{id})_*H\cong f_*\mathrm{id}_*H$ followed by $f_*$ of $\mathrm{id}_*\cong\mathrm{id}$ is the transport along $f\circ\mathrm{id}=f$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (f : X ⟶ Y)

theorem WeilConjectures.CurveTrace.GaloisPush.pushComp_id_left (H : SmallEtaleAbelianSheaf X) :
    (smallEtalePushforwardComp (𝟙 X) f).inv.app H ≫ (smallEtalePushforward f).map ((smallEtalePushforwardId X).hom.app H) =
      (eqToHom (congrArg smallEtalePushforward (Category.id_comp f))).app H := by sorry
