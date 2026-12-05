-- Prove2me | solution 1 for WeilConjectures.Etale.supportedTrace_eq_of_ambient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:21.105979+00:00
-- url     : https://prove2.me/submissions/3e486197-f50c-4530-b610-e67aba878e3f

import Mathlib
import Definitions.hex_c2.hex_41.Def_WeilConjectures_Etale_TraceFlatSupportTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.supportedTrace_eq_of_ambient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- The trace with supports depends only on the map to the ambient pushforward -/
theorem _root_.solution {U U' P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
    (j' : U' ⟶ P) [IsOpenImmersion j'] (p : P ⟶ Y) [IsFinite p] [Flat (j ≫ p)]
    [LocallyOfFinitePresentation (j ≫ p)] [Flat (j' ≫ p)] [LocallyOfFinitePresentation (j' ≫ p)]
    (m : (smallEtalePullback (j' ≫ p) ⋙ shriek j') ⋙ smallEtalePushforward p ⟶
      (smallEtalePullback (j ≫ p) ⋙ shriek j) ⋙ smallEtalePushforward p)
    (hm : m ≫ supportedToAmbient j p = supportedToAmbient j' p) :
    supportedTrace j' p = m ≫ supportedTrace j p := by
  refine NatTrans.ext (funext fun F => ?_)
  ext V a
  apply IsTraceSection.unique p F (exists_supportedTraceSection j' p F V.unop a).choose_spec
  have h := (exists_supportedTraceSection j p F V.unop ((m.app F).hom.app V a)).choose_spec
  have hα := ConcreteCategory.congr_hom (congrArg (fun k => (k.app F).hom.app V) hm) a
  exact hα ▸ h

end WeilConjectures.Etale
end

end
