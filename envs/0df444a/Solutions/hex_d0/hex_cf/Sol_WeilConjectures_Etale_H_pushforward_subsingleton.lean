-- Prove2me | solution 1 for WeilConjectures.Etale.H_pushforward_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:23.955165+00:00
-- url     : https://prove2.me/submissions/6755f4d7-5b64-46c3-803f-7530431f3b71

import Mathlib
import Definitions.hex_0d.hex_93.Def_WeilConjectures_Etale_RelativeAcyclicityComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.H_pushforward_subsingleton`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

variable {f}

attribute [local instance] Ext.subsingleton_of_injective

/-- Higher cohomology of a pushforward of a relatively acyclic sheaf vanishes -/
theorem _root_.solution {𝔅 : Set X.Etale}
    (h𝔅 : ∀ U : X.Etale, Sieve.generate (fun V (_ : V ⟶ U) ↦ V ∈ 𝔅) ∈ smallEtaleSiteTopology X U)
    {G : SmallEtaleAbelianSheaf Y} (hG : RelAcyclic f 𝔅 G) (q : ℕ) :
    Subsingleton (((smallEtalePushforward f).obj G).H (q + 1)) := by
  induction q generalizing G with
  | zero =>
    have hS := shortExact_map_injSeq h𝔅 hG
    have hT : IsTerminal (termObj X) := termIsTerminal X

    have hsurj : Function.Surjective
        (((injSeq G).map (smallEtalePushforward f)).g.hom.app (op (termObj X))) :=
      surjective_app_terminal_of_H_one _ (injSeq_shortExact G) (baseChangeTerminal f hT)
        (hG.1 0)
    refine ⟨fun x y ↦ ?_⟩
    have key : ∀ z : ((smallEtalePushforward f).obj G).H 1, z = 0 := fun z ↦ by
      obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _)
        (zero_add 1)
      obtain ⟨a, ha⟩ := hsurj (Sheaf.H.equiv₀ _ hT z₃)
      have hz : z₃ = (((Sheaf.H.equiv₀ _ hT).symm a)).comp
          (Ext.mk₀ ((injSeq G).map (smallEtalePushforward f)).g) (add_zero 0) := by
        rw [← Sheaf.H.map_apply, Sheaf.H.equiv₀_symm_naturality, ha, AddEquiv.symm_apply_apply]
      rw [← hz₃, hz, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
      rfl
    rw [key x, key y]
  | succ q ih =>
    have hS := shortExact_map_injSeq h𝔅 hG
    have hQ := ih hG.X₃
    refine ⟨fun x y ↦ ?_⟩
    have key : ∀ z : ((smallEtalePushforward f).obj G).H (q + 2), z = 0 := fun z ↦ by
      obtain ⟨z₃, hz₃⟩ := Ext.covariant_sequence_exact₁ _ hS z (Subsingleton.elim _ _)
        (show q + 1 + 1 = q + 2 by omega)
      have hQ' : Subsingleton (Ext _ ((injSeq G).map (smallEtalePushforward f)).X₃ (q + 1)) := hQ
      rw [← hz₃, Subsingleton.elim z₃ 0, Ext.zero_comp]
      rfl
    rw [key x, key y]

end WeilConjectures.Etale
end

end
