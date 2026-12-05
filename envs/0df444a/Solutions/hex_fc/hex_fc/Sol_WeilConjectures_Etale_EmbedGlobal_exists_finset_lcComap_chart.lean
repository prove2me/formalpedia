-- Prove2me | solution 1 for WeilConjectures.Etale.EmbedGlobal.exists_finset_lcComap_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:51.767793+00:00
-- url     : https://prove2.me/submissions/417cde1a-0f34-45b1-bc54-8c537b26943c

import Mathlib
import Definitions.hex_60.hex_16.Def_WeilConjectures_Etale_FiniteApproximationChart
import Definitions.hex_c1.hex_b4.Def_WeilConjectures_Etale_SubalgebraFibreProductMapHeavy
import Theorems.hex_1e.hex_69.Thm_WeilConjectures_Etale_EmbedGlobal_isPullback_fin

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.EmbedGlobal.exists_finset_lcComap_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.EmbedGlobal

open HenselPair (specAlg lcComap)
open WeilConjectures.Etale.Embed (mapPB specAlg_comp_specAlg)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Transport

variable {X X' Y S P K B V : Scheme.{u}}
  {a : S ⟶ X}
  {f : X' ⟶ X}
  {v : V ⟶ X}
  {p : P ⟶ S}

variable {jK : K ⟶ X'}
  {kK : K ⟶ S}
  (hK : IsPullback jK kK f a)

end Transport

end WeilConjectures.Etale.EmbedGlobal

namespace WeilConjectures.Etale.EmbedGlobal

open HenselPair (specAlg lcComap)
open WeilConjectures.Etale.Embed (mapPB specAlg_comp_specAlg)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Chart

variable {X X' : Scheme.{u}} (f : X' ⟶ X) [QuasiCompact f] [QuasiSeparated f]
  {W : X.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen (f ⁻¹ᵁ W))
  {Vs : Scheme.{u}} (v : Vs ⟶ X) [hV : IsAffine Vs] [hv : AlgebraicGeometry.Etale v]
  (hVW : ⊤ ≤ v ⁻¹ᵁ W)

include hW hW' hV hv hVW in

/-- Locally constant functions on $V\times_XX'$ come from a finite approximation of $X'$ -/
theorem _root_.solution (E : Type*) [AddCommGroup E]
    (F : LocallyConstant ↥(pullback v f : Scheme.{u}) E) :
    letI := (f.app W).hom.toAlgebra
    ∃ S : Finset Γ(X', f ⁻¹ᵁ W), (∀ s ∈ S, IsIntegral Γ(X, W) s) ∧
      ∀ T : Set Γ(X', ⊤), (↑S : Set Γ(X', f ⁻¹ᵁ W)) ⊆ subA Γ(X, W) (gensAt f T W) →
        ∃ F', lcComap E (mapPB v f (fromFin f T) (toFin f T) (toFin_fromFin f T)) F' = F := by
  let := (v.appLE W ⊤ hVW).hom.toAlgebra
  let := (f.app W).hom.toAlgebra
  have : Algebra.Etale Γ(X, W) Γ(Vs, ⊤) :=
    RingHom.etale_algebraMap.1 (etale_appLE hW v hVW)
  have hK := isPullback_source f hW hW'
  obtain ⟨S, hS, H⟩ := Embed.exists_finset_lcComap (A := Γ(X, W)) (C := Γ(Vs, ⊤))
    (K := Γ(X', f ⁻¹ᵁ W)) (lcComap E (isPullback_transport (p := specAlg Γ(X, W) Γ(Vs, ⊤))
      hK Vs.isoSpec.symm (isoSpec_inv_hom_eq hW v hVW)).isoPullback.hom F)
  refine ⟨S, hS, fun T hT ↦ ?_⟩
  exact surjective_lcComap_transport (toFin_fromFin f T) hK
    (isPullback_fin f T ⟨W, hW⟩) (specAlg_comp_specAlg (subA Γ(X, W) (gensAt f T W)))
    (fromSpec_toFin f T ⟨W, hW⟩ hW') Vs.isoSpec.symm (isoSpec_inv_hom_eq hW v hVW) E F
    (H _ hT)

end Chart

end WeilConjectures.Etale.EmbedGlobal
end

end
