-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:27.476985+00:00
-- url     : https://prove2.me/submissions/ad112a16-5545-4473-a97d-8f2bb84a9c2d

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_d7.hex_d7.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoethHeavy2
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isConstructibleTorsion_pushforward_finite_of_generic`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

/-- Finite pushforward is constructible, from generic local constancy -/
theorem _root_.solution (hgen : GenericPushforwardLcc.{u})
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] (π : Y ⟶ X) [IsFinite π]
    {G : SmallEtaleAbelianSheaf Y} (hG : IsConstructibleTorsion G) :
    IsConstructibleTorsion ((smallEtalePushforward π).obj G) := by
  intro U
  have : IsAffine U.1.toScheme := U.2
  have : IsNoetherian U.1.toScheme := ⟨⟩
  let h := IsPullback.of_hasPullback π U.1.ι
  have hGP : IsConstructibleTorsion ((smallEtalePullback (pullback.fst π U.1.ι)).obj G) :=
    isConstructibleTorsion_pullback _ hG
  obtain ⟨T, hT⟩ := exists_stratification_pushforward_finite_of_generic hgen
    (pullback.snd π U.1.ι) hGP
  refine ⟨T, fun o ↦ ?_⟩
  exact (isFiniteLocallyConstant_iso
    ((smallEtalePullback (T.map o)).mapIso ((bcIso h).app G))).mpr (hT o)

end WeilConjectures.TraceFormula.Finiteness
end

end
