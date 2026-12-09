-- Prove2me | solution 1 for RamanujanPetersson.EtFinite.hcZero_open
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:13:46.695772+00:00
-- url     : https://prove2.me/submissions/da5470f6-855e-40ad-b003-fb39f32bd412

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004
import Definitions.hex_ae.hex_08.Def_RPLib_FX_EtPD2A_004

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPD2A
open RamanujanPetersson.EtFinite

namespace RamanujanPetersson.EtFinite.HcOpenSol

theorem Hmap_zero_injective' {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {F G : EtSh Λ X} (φ : F ⟶ G)
    (hφ : Mono φ) : Function.Injective (Hmap Λ φ 0) := by
  intro a b h
  obtain ⟨a, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 a
  obtain ⟨b, rfl⟩ := (Abelian.Ext.mk₀_bijective _ _).2 b
  rw [Hmap_apply, Hmap_apply, Abelian.Ext.mk₀_comp_mk₀, Abelian.Ext.mk₀_comp_mk₀] at h
  rw [(cancel_mono φ).1 ((Abelian.Ext.mk₀_bijective _ _).1 h)]

theorem mono_extForget_app' {Λ : Type} [CommRing Λ] {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀)
    (ι : U ⟶ X₀) [IsOpenImmersion ι] (F : EtSh Λ X₀) : Mono ((extForget c₀ ι Λ).app F) := by
  have : Mono ((lshPullAdj ι Λ).counit.app F) := by
    rw [lshPullAdj_counit_app]
    have := mono_lshAdj_counit ι Λ F
    infer_instance
  rw [extForget_app]
  infer_instance

end RamanujanPetersson.EtFinite.HcOpenSol

theorem solution
    {Λ : Type} [CommRing Λ] {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀)
    (ι : U ⟶ X₀) [IsOpenImmersion ι] (F : EtSh Λ X₀) (h : HcZero c₀ F) :
    HcZero (openCpt c₀ ι) ((pull ι Λ).obj F) := by
  have : Subsingleton (c₀.Hc Λ Set.univ F 0) := h
  have := RamanujanPetersson.EtFinite.HcOpenSol.mono_extForget_app' c₀ ι F
  exact (RamanujanPetersson.EtFinite.HcOpenSol.Hmap_zero_injective'
    ((((openCpt c₀ ι).ext Λ).mapIso (cutUnivIso _)).hom ≫
      (extForget c₀ ι Λ).app F ≫ ((c₀.ext Λ).mapIso (cutUnivIso F)).inv) inferInstance).subsingleton
