-- Prove2me | Theorems.hex_1d.hex_dd.Thm_WeilConjectures_Homological_derivedCompIso_commShift
-- name    : WeilConjectures.Homological.derivedCompIso_commShift
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:05.983049+00:00
-- url     : https://prove2.me/theorems/1ddd86e7-bdb8-5d93-a913-ba3738a09040
-- title:
--   The composition isomorphism of derived exact functors commutes with shifts
-- statement:
--   For exact functors $F:\mathcal C\to\mathcal D$, $H:\mathcal D\to\mathcal E$ between abelian categories, the isomorphism $D(HF)\cong D(H)\circ D(F)$ on derived categories (`derivedCompIso`) commutes with shifts.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 1.1–1.2, pp. 162–171. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b2.hex_b4.Def_WeilConjectures_CurveTrace_TraceDerivedExactFunctors

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal (derivedCompIso)
variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

theorem WeilConjectures.Homological.derivedCompIso_commShift (F : C ⥤ D) (H : D ⥤ E) [F.Additive] [H.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    NatTrans.CommShift (derivedCompIso F H).hom ℤ := by sorry
