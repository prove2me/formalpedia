-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Res.hfin_bijective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:41:41.325094+00:00
-- url     : https://prove2.me/submissions/1919fc95-1478-42a5-9a0e-fd47337ef4ff

import Mathlib
import Definitions.hex_a8.hex_15.Def_WeilConjectures_HigherDirectImage_CurveResFinite
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Res.hfin_bijective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Res

open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Scheme.{u}}

section Finite

variable (f : Y ⟶ X)

/-- Cohomology of a finite pushforward by restriction -/
theorem _root_.solution [IsFinite f] (G : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    Function.Bijective (hfin f G q) := by
  have hτ : IsIso (tau f) := by
    rw [tau]
    infer_instance
  have e : ∀ y, hfin f G q y = (Ext.mk₀ (tau f)).comp
      (extAdj (smallEtalePullbackPushforwardAdjunction f) _ G q y) (zero_add q) := by
    intro y
    rw [hfin_apply, Gabber.res_apply, extAdj_apply, Ext.comp_assoc_of_third_deg_zero]
  have hb := extAdj_bijective (smallEtalePullbackPushforwardAdjunction f)
    (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) G q
  refine ⟨fun a b h ↦ hb.1 ?_, fun z ↦ ?_⟩
  · rw [e, e] at h
    have := congrArg (fun w ↦ (Ext.mk₀ (inv (tau f))).comp w (zero_add q)) h
    simpa only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.mk₀_id_comp] using this
  · obtain ⟨y, hy⟩ := hb.2 ((Ext.mk₀ (inv (tau f))).comp z (zero_add q))
    refine ⟨y, ?_⟩
    rw [e, hy, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
      Ext.mk₀_id_comp]

end Finite

end WeilConjectures.HigherDirectImage.Res
end

end
