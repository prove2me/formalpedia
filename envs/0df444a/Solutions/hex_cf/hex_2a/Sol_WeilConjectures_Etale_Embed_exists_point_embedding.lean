-- Prove2me | solution 1 for WeilConjectures.Etale.Embed.exists_point_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:10:14.424781+00:00
-- url     : https://prove2.me/submissions/7e04a6f1-f300-4ef2-af95-a81cdcf7e2dd

import Mathlib
import Definitions.hex_13.hex_bb.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbeddingHeavy3
import Theorems.hex_6d.hex_34.Thm_WeilConjectures_Etale_Embed_exists_epi_genTot
import Theorems.hex_e4.hex_b1.Thm_WeilConjectures_Etale_Embed_exists_locData

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.Embed.exists_point_embedding`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg lcRestrFlat)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Iota

variable {Z Y W : Scheme.{u}}
  (π : W ⟶ Z)
  (E : Ab.{u + 1})

end Iota

variable {A : Type u} [CommRing A]

local notation "𝕏" => Spec (CommRingCat.of A)

attribute [instance] SpecPres.ring SpecPres.alg SpecPres.etale

/-- A constructible torsion sheaf on a noetherian affine scheme maps to a finite pushforward injectively at a point -/
theorem _root_.solution [IsNoetherianRing A] {G : SmallEtaleAbelianSheaf 𝕏}
    (hG : IsConstructibleTorsion G) (x : 𝕏) :
    ∃ (d : HenselPair.FinitePushforwardDatum A) (χ : G ⟶ d.sheaf), InjOver χ x := by

  obtain ⟨O, -, hxO, hdata⟩ := exists_locData hG x
  obtain ⟨W, q, -, w, E, e, -, -, -, -, hlift⟩ := hdata x hxO (specializes_refl x)
  obtain ⟨S, hS⟩ := exists_epi_genTot hG
  let K : Type u := W.residueField w
  let g₀ : Spec (.of K) ⟶ W := W.fromSpecResidueField w
  let _ : Algebra A K := (Spec.preimage (g₀ ≫ q)).hom.toAlgebra
  have hg : specAlg A K = g₀ ≫ q := Spec.map_preimage _
  let β : (smallEtalePullback (specAlg A K)).obj G ≅ LocConstU.LC (X := Spec (.of K)) E :=
    (eqToIso (congrArg smallEtalePullback hg)).app G ≪≫ (smallEtalePullbackComp g₀ q).app G ≪≫
      (smallEtalePullback g₀).mapIso e ≪≫ asIso (lcRestrFlat g₀ E)
  have hψ := injOver_unit_comp (specAlg A K) G β x (fun Ω _ _ s hs ↦ by
    obtain ⟨l, hl, hlw⟩ := hlift Ω s hs
    obtain ⟨⟨w', a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω W).symm.surjective l
    have hw' : w' = w := by
      rw [← hlw]
      exact (Scheme.fromSpecResidueField_apply w' _).symm
    subst hw'
    refine ⟨Spec.map a, ?_⟩
    rw [← hl, hg]
    rfl)

  obtain ⟨B, hB, χ, hχ⟩ := exists_factor_iotaB E S
    ((smallEtalePullbackPushforwardAdjunction (specAlg A K)).unit.app G ≫
      (smallEtalePushforward (specAlg A K)).map β.hom)
  have hπ : IsFinite (specAlg A B) := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 hB)
  refine ⟨⟨Spec (.of B), specAlg A B, E⟩,
    χ ≫ (smallEtalePushforward (specAlg A B)).map (LocConstU.constIsoLC E).inv, ?_⟩
  apply injOver_comp_of_isIso
  apply injOver_of_comp (ψ := iotaB E B)
  rw [hχ]
  exact hψ

end WeilConjectures.Etale.Embed
end

end
