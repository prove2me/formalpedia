-- Prove2me | solution 1 for WeilConjectures.Etale.CurveCd.finite_integralClosure_sections_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:44.922964+00:00
-- url     : https://prove2.me/submissions/df366f14-1c6c-4046-b545-92881be62251

import Mathlib
import Theorems.hex_79.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_injective
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CurveCd.finite_integralClosure_sections_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.CurveCd

open WeilConjectures.Etale WeilConjectures.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]

open WeilConjectures.TraceFormula.Finiteness in

/-- Finiteness of the integral closure over an affine open of a scheme of finite type over a field -/
theorem _root_.solution (k : Type) [Field k] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X]
    [LocallyOfFiniteType f] [QuasiCompact f] {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U)) := by
  let _ := (f.app U).hom.toAlgebra
  have h1 : (g.appLE ⊤ U le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  have h2 : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective
  let φ0 : k →+* Γ(Y, U) := (g.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ0 : φ0.FiniteType := h1.comp h2
  let _ := φ0.toAlgebra
  have : Algebra.FiniteType k Γ(Y, U) := hφ0
  obtain ⟨Us, hUs, hfin, heq⟩ := X.isBasis_affineOpens.exists_finite_of_isCompact
    (f.isCompact_preimage hU.isCompact)
  have : Finite Us := hfin.to_subtype
  have hle : ∀ V : Us, V.1 ≤ f ⁻¹ᵁ U := fun V ↦ heq ▸ le_sSup V.2
  let _ : ∀ V : Us, Algebra Γ(Y, U) Γ(X, V.1) := fun V ↦
    (f.appLE U V.1 (hle V)).hom.toAlgebra
  have : ∀ V : Us, Algebra.FiniteType Γ(Y, U) Γ(X, V.1) := fun V ↦
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨U, hU⟩
      ⟨V.1, hUs V.2⟩ (hle V)
  let φ : ∀ V : Us, Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(Y, U)] Γ(X, V.1) := fun V ↦
    { (X.presheaf.map (homOfLE (hle V)).op).hom with
      commutes' := fun r ↦ by
        change (X.presheaf.map (homOfLE (hle V)).op).hom ((f.app U).hom r) =
          (f.appLE U V.1 (hle V)).hom r
        rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] }
  refine finite_integralClosure_of_injective k Γ(Y, U) Γ(X, f ⁻¹ᵁ U)
    (fun V : Us ↦ Γ(X, V.1)) φ fun s t h ↦ ?_
  exact X.sheaf.eq_of_locally_eq' (fun V : Us ↦ V.1) (f ⁻¹ᵁ U) (fun V ↦ homOfLE (hle V))
    (by rw [heq, sSup_eq_iSup']) s t h

end WeilConjectures.Etale.CurveCd
end

end
