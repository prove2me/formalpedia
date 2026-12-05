-- Prove2me | solution 1 for WeilConjectures.Etale.stageSec_bcComp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:31:52.097862+00:00
-- url     : https://prove2.me/submissions/4ece4253-516a-46f6-a9cf-1e009c66b3eb

import Mathlib
import Definitions.hex_b9.hex_bb.Def_WeilConjectures_Etale_SubsingletonH1OfIsLimitDefs
import Theorems.hex_19.hex_13.Thm_WeilConjectures_Etale_pbAux1
import Theorems.hex_3e.hex_dc.Thm_WeilConjectures_Etale_pbAux2
import Theorems.hex_e8.hex_08.Thm_WeilConjectures_Etale_pbAux3

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.stageSec_bcComp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

/-- Compatibility of `stageSec` with iterated base change -/
theorem _root_.solution {Y : Scheme.{u}} (W : Y.Etale) {T : Scheme.{u}} (π : T ⟶ W.left) :
    stageSec W π ≫ (bcComp π W.hom).hom.app W =
      WeilConjectures.Etale.GabberAffine.tZ π ≫ (smallEtaleBaseChange π).map (stageDiag W) := by
  apply MorphismProperty.Over.Hom.ext
  refine (MorphismProperty.Comma.comp_left _ _).trans
    (Eq.trans ?_ (MorphismProperty.Comma.comp_left _ _).symm)
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp [stageSec, stageDiag, WeilConjectures.Etale.GabberAffine.tZ, bcComp, smallEtaleBaseChange]
      exact (WeilConjectures.Etale.pbAux1 W.hom π _).trans ((pullback.lift_fst _ _ _).trans (Category.comp_id _).symm)
    · simp [stageSec, stageDiag, WeilConjectures.Etale.GabberAffine.tZ, bcComp, smallEtaleBaseChange]
      refine (WeilConjectures.Etale.pbAux2 W.hom π _).trans ?_
      rw [pullback.lift_snd_assoc, Category.id_comp]
      exact (Category.comp_id _).symm
  · simp [stageSec, stageDiag, WeilConjectures.Etale.GabberAffine.tZ, bcComp, smallEtaleBaseChange]
    exact (WeilConjectures.Etale.pbAux3 W.hom π _).trans (pullback.lift_snd _ _ _)

end WeilConjectures.Etale
end

end
