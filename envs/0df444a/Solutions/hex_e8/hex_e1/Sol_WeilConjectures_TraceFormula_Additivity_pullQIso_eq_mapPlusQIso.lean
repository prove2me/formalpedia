-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Additivity.pullQIso_eq_mapPlusQIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:19:02.728672+00:00
-- url     : https://prove2.me/submissions/1aeb3cd2-c15a-4c8c-a8a9-3aa7e94c5030

import Mathlib
import Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed
import Definitions.hex_1d.hex_11.Def_WeilConjectures_TraceFormula_AdditivityNaturalPull

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Additivity.pullQIso_eq_mapPlusQIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section Rho

variable {C C' D : Type*}
  [Category* C]
  [Category* C']
  [Category* D]
  [Abelian C]
  [Abelian C']
  [Abelian D]
  [HasDerivedCategory C]
  [HasDerivedCategory C']
  [HasDerivedCategory D]
  (P : C ⥤ C')
  [P.Additive]
  {F : C ⥤ D}
  {F' : C' ⥤ D}
  [F.Additive]
  [F'.Additive]

end Rho

section RhoCx

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

set_option backward.isDefEq.respectTransparency false in
omit [HasDerivedCategory D] in

/-- Two descriptions of an exact functor on bounded-below derived categories agree -/
theorem _root_.solution (L : CochainComplex.Plus C) : pullQIso P L = mapPlusQIso P L := by
  apply Iso.ext
  apply DerivedCategory.Plus.ι.map_injective
  rw [ι_map_pullQIso]
  simp only [mapPlusQIso, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]

variable [EnoughInjectives C]
  [EnoughInjectives C']
  {F : C ⥤ D}
  {F' : C' ⥤ D}
  [F.Additive]
  [F'.Additive]

end RhoCx

section CompIso

variable {C₁ C₂ D : Type*}
  [Category* C₁]
  [Category* C₂]
  [Category* D]
  [Abelian C₁]
  [Abelian C₂]
  [Abelian D]
  [HasDerivedCategory C₁]
  [HasDerivedCategory C₂]
  [HasDerivedCategory D]
  [EnoughInjectives C₁]
  [EnoughInjectives C₂]
  (F : C₁ ⥤ C₂)
  [F.Additive]
  [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]
  (Γ₂ : C₂ ⥤ D)
  [Γ₂.Additive]
  (Γ₁ : C₁ ⥤ D)
  [Γ₁.Additive]

end CompIso

end WeilConjectures.TraceFormula.Additivity
end

end
