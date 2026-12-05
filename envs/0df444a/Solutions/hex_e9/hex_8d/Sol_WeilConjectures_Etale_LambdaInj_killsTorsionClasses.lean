-- Prove2me | solution 1 for WeilConjectures.Etale.LambdaInj.killsTorsionClasses
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:13.001565+00:00
-- url     : https://prove2.me/submissions/d1389d65-9708-4bd8-ab3e-957d0d00eb9e

import Mathlib
import Definitions.hex_24.hex_19.Def_WeilConjectures_Etale_CohColimEtaleHeavy1
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_Etale_LambdaInjKillHeavy1
import Theorems.hex_1c.hex_07.Thm_WeilConjectures_Etale_Cech_ext_subsingleton_of_cechAcyclic
import Theorems.hex_7b.hex_1b.Thm_WeilConjectures_Etale_CohColim_cechAcyclic_colimit
import Theorems.hex_8a.hex_7e.Thm_WeilConjectures_Etale_CohColim_extCommutes_succ
import Theorems.hex_29.hex_f8.Thm_WeilConjectures_Etale_CohColim_extCommutes_zero_of_secColim

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.LambdaInj.killsTorsionClasses`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Sections

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}]

end Sections

variable {X : Scheme.{u}}

variable (F : SmallEtaleAbelianSheaf X)

variable {F}

/-- On a quasi-compact quasi-separated scheme, torsion classes are killed by torsion embeddings -/
theorem _root_.solution (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    GabberAffine.KillsTorsionClasses X := by
  intro q F hF ξ
  obtain ⟨hc⟩ := isColimit_torsCocone hF
  obtain ⟨k, x, hx⟩ := (CohColim.extCommutes_topL (q + 1) hc).surj ξ
  let N := k.down.factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  let G : SmallEtaleAbelianSheaf X := tors F N
  let ι : G ⟶ F := kernel.ι (N • 𝟙 F)
  let j := torsEmb G N (nsmul_id_tors F N)
  have hJ : HenselPair.IsTorsionSheaf (tors (Injective.under G) N) :=
    isTorsionSheaf_of_nsmul_id (Nat.pos_of_ne_zero hN) (nsmul_id_tors _ N)
  refine ⟨pushout ι j, pushout.inl ι j, inferInstance, isTorsionSheaf_pushout ι j hF hJ, ?_⟩
  have hsub : Subsingleton (Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X))
      (tors (Injective.under G) N) (q + 1)) :=
    ext_free_tors_subsingleton (smallEtaleSiteTopology X) (Injective.under G) hN (topEtale X) q
  have hx' : CohColim.push ι x = ξ := hx
  rw [← CohColim.push_apply, ← hx', CohColim.push_push, pushout.condition, ← CohColim.push_push,
    Subsingleton.elim (CohColim.push j x) 0, map_zero]

end WeilConjectures.Etale.LambdaInj
end

end
