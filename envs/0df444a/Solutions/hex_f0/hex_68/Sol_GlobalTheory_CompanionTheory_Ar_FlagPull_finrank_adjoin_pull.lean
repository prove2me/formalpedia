-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.finrank_adjoin_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:26:28.067788+00:00
-- url     : https://prove2.me/submissions/f4c92e4a-2713-416e-a9c9-aaf34c237c0f

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {Ω₀ Ω₀' Ω Ω' : Type} [Field Ω₀] [Field Ω₀'] [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (fn : Ω₀ →+* Ω) (fn' : Ω₀' →+* Ω') (ψ : Ω₀ ≃+* Ω₀') (i : Ω →+* Ω')
    (hc : fn'.comp ψ.toRingHom = i.comp fn) {T : Type} (w : T → Ω) :
    letI := fn.toAlgebra
    letI := fn'.toAlgebra
    Module.finrank (IntermediateField.adjoin Ω₀' (Set.range fun q => i (w q))) Ω' =
      Module.finrank i.fieldRange Ω' * Module.finrank (IntermediateField.adjoin Ω₀ (Set.range w)) Ω := by
  letI := fn.toAlgebra
  letI := fn'.toAlgebra
  set A := IntermediateField.adjoin Ω₀ (Set.range w) with hA
  set A' := IntermediateField.adjoin Ω₀' (Set.range fun q => i (w q)) with hA'
  have hQ : A'.toSubfield = A.toSubfield.map i := by
    show Subfield.closure _ = Subfield.map i (Subfield.closure _)
    rw [RingHom.map_field_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    congr 2
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨ψ.symm a, ?_⟩
      show i (fn (ψ.symm a)) = fn' a
      have := RingHom.congr_fun hc (ψ.symm a)
      simpa using this.symm
    · rintro ⟨a, rfl⟩
      refine ⟨ψ a, ?_⟩
      exact RingHom.congr_fun hc a
  have hmem : ∀ x ∈ A, i x ∈ A' := fun x hx => by
    have : i x ∈ A'.toSubfield := by
      rw [hQ]
      exact ⟨x, hx, rfl⟩
    exact this
  have hsurj : ∀ x ∈ A', ∃ a ∈ A, i a = x := fun x hx => by
    have : x ∈ A'.toSubfield := hx
    rw [hQ] at this
    obtain ⟨a, ha, rfl⟩ := this
    exact ⟨a, ha, rfl⟩
  have hle : ∀ x ∈ A', x ∈ i.fieldRange := fun x hx => by
    obtain ⟨a, -, rfl⟩ := hsurj x hx
    exact ⟨a, rfl⟩
  let g : A' →+* i.fieldRange :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI := g.toAlgebra
  haveI : IsScalarTower A' i.fieldRange Ω' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e₀ : A →+* A' :=
    { toFun := fun x => ⟨i x.1, hmem x.1 x.2⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun x y => Subtype.ext (map_mul i x.1 y.1)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun x y => Subtype.ext (map_add i x.1 y.1) }
  let e₁ : A ≃+* A' := RingEquiv.ofBijective e₀
    ⟨fun x y h => Subtype.ext (i.injective (congrArg Subtype.val h)), fun x => by
      obtain ⟨a, ha, e⟩ := hsurj x.1 x.2
      exact ⟨⟨a, ha⟩, Subtype.ext e⟩⟩
  let e₂ : Ω ≃+* i.fieldRange := RingEquiv.ofBijective i.rangeRestrictField
    ⟨fun x y h => i.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, Subtype.ext ha⟩⟩
  have h1 : Module.finrank A Ω = Module.finrank A' i.fieldRange :=
    Algebra.finrank_eq_of_equiv_equiv e₁ e₂ (by ext x; rfl)
  rw [← Module.finrank_mul_finrank A' i.fieldRange Ω', h1, mul_comm]
end GlobalTheory.CompanionTheory.Ar.FlagPull
