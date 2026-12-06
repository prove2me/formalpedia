-- Prove2me | solution 1 for GlobalTheory.TorsMono.hom_ext_of_isFinite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:35:44.980924+00:00
-- url     : https://prove2.me/submissions/ed508df7-63f9-4bdd-bf85-a78027c5c4fc

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtOfIsFinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsMono
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.TorsionFormCompare
theorem solution {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (T : Over (Sp R))
    [IsFinite T.hom] {X : Scheme.{0}} [IsAffine X] {f g : T.left ⟶ X}
    (h : ∀ e, thickι (maximalIdeal R) e T ≫ f = thickι (maximalIdeal R) e T ≫ g) : f = g := by
  have : IsAffine T.left := isAffine_of_isAffineHom T.hom
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (T.left.isoSpec.inv ≫ T.hom)
  have hf : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  rw [IsFinite.SpecMap_iff] at hf
  letI : Algebra R Γ(T.left, ⊤) := φ.hom.toAlgebra
  have : Module.Finite R Γ(T.left, ⊤) := hf
  obtain ⟨a, ha⟩ := Spec.map_surjective (T.left.isoSpec.inv ≫ f ≫ X.isoSpec.hom)
  obtain ⟨b, hb⟩ := Spec.map_surjective (T.left.isoSpec.inv ≫ g ≫ X.isoSpec.hom)
  suffices a = b by
    rw [this, hb, cancel_epi, cancel_mono] at ha
    exact ha.symm
  ext s
  rw [← sub_eq_zero, ← Submodule.mem_bot R, ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := Γ(T.left, ⊤))
    (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top, Submodule.mem_iInf]
  intro e
  let J : Ideal Γ(T.left, ⊤) := (maximalIdeal R ^ (e + 1)).map φ.hom
  let q : Γ(T.left, ⊤) ⟶ CommRingCat.of (Γ(T.left, ⊤) ⧸ J) := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let σ : CommRingCat.of (R ⧸ maximalIdeal R ^ (e + 1)) ⟶ CommRingCat.of (Γ(T.left, ⊤) ⧸ J) :=
    CommRingCat.ofHom (Ideal.quotientMap J φ.hom Ideal.le_comap_map)
  have w : (Spec.map q ≫ T.left.isoSpec.inv) ≫ T.hom = Spec.map σ ≫ thick R (maximalIdeal R) e := by
    rw [Category.assoc, ← hφ, ← Spec.map_comp]
    exact (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _)
  have hl : pullback.lift _ _ w ≫ thickι (maximalIdeal R) e T = Spec.map q ≫ T.left.isoSpec.inv :=
    pullback.lift_fst _ _ _
  have e₁ : a ≫ q = b ≫ q := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, ha, hb, ← reassoc_of% hl, ← reassoc_of% hl, reassoc_of% h e]
  have e₂ : a.hom s - b.hom s ∈ J := Ideal.Quotient.eq.1 (congrArg (fun u => u.hom s) e₁)
  refine Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ e)) ?_
  rw [Ideal.smul_top_eq_map]
  exact e₂
