-- Prove2me | solution 1 for WeilConjectures.Etale.exists_triple_dominating_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:10.337978+00:00
-- url     : https://prove2.me/submissions/47f88059-ebce-4ce3-85c9-bb92c27cf9cf

import Mathlib
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Theorems.hex_03.hex_6b.Thm_WeilConjectures_Etale_locallyProjective_pullback_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_triple_dominating_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)

namespace WeilConjectures.Etale

open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst isPullback_toImage_of_section)

set_option backward.isDefEq.respectTransparency.types false in

/-- Three models of the same map have a common dominating model -/
theorem _root_.solution {K : Type} [Field K] {X P₁ P₂ P₃ S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j₁ : X ⟶ P₁) [IsOpenImmersion j₁] (p₁ : P₁ ⟶ S) [IsProper p₁]
    (j₂ : X ⟶ P₂) [IsOpenImmersion j₂] (p₂ : P₂ ⟶ S) [IsProper p₂]
    (j₃ : X ⟶ P₃) [IsOpenImmersion j₃] (p₃ : P₃ ⟶ S) [IsProper p₃]
    [LocallyOfFiniteType (p₁ ≫ w)] [LocallyOfFiniteType (p₂ ≫ w)] [LocallyOfFiniteType (p₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp₁ : LocallyProjective K p₁) (hp₂ : LocallyProjective K p₂) (hp₃ : LocallyProjective K p₃)
    (h₁₂ : j₁ ≫ p₁ = j₂ ≫ p₂) (h₂₃ : j₂ ≫ p₂ = j₃ ≫ p₃) :
    ∃ (T : Scheme.{0}) (u : X ⟶ T) (a₁ : T ⟶ P₁) (a₂ : T ⟶ P₂) (a₃ : T ⟶ P₃),
      IsOpenImmersion u ∧ IsProper a₁ ∧ IsProper a₂ ∧ IsProper a₃ ∧
      LocallyProjective K a₁ ∧ LocallyProjective K a₂ ∧ LocallyProjective K a₃ ∧
      a₁ ≫ p₁ = a₂ ≫ p₂ ∧ a₂ ≫ p₂ = a₃ ≫ p₃ ∧
      IsPullback u (𝟙 X) a₁ j₁ ∧ IsPullback u (𝟙 X) a₂ j₂ ∧ IsPullback u (𝟙 X) a₃ j₃ := by
  let c : pullback p₁ p₂ ⟶ S := pullback.fst p₁ p₂ ≫ p₁
  let e := pullback.fst c p₃
  let π₁ := e ≫ pullback.fst p₁ p₂
  let π₂ := e ≫ pullback.snd p₁ p₂
  let π₃ := pullback.snd c p₃
  let i₀ := pullback.lift j₁ j₂ h₁₂
  let i : X ⟶ pullback c p₃ := pullback.lift i₀ j₃ (by
    change i₀ ≫ pullback.fst p₁ p₂ ≫ p₁ = _
    rw [pullback.lift_fst_assoc, h₁₂, h₂₃])
  have hi₁ : i ≫ π₁ = j₁ := by
    change i ≫ pullback.fst c p₃ ≫ pullback.fst p₁ p₂ = j₁
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  have hi₂ : i ≫ π₂ = j₂ := by
    change i ≫ pullback.fst c p₃ ≫ pullback.snd p₁ p₂ = j₂
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  have hi₃ : i ≫ π₃ = j₃ := pullback.lift_snd _ _ _
  have : IsImmersion i := by
    have : IsImmersion (i ≫ π₁) := by rw [hi₁]; infer_instance
    exact IsImmersion.of_comp i π₁
  have : IsProper (pullback.fst p₁ p₂) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsProper (pullback.snd p₁ p₂) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsProper e := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsProper π₃ := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsProper π₁ := by dsimp only [π₁]; infer_instance
  have : IsProper π₂ := by dsimp only [π₂]; infer_instance

  have hL₁₂f : LocallyProjective K (pullback.fst p₁ p₂) := locallyProjective_pullback_fst p₁ p₂ w hp₂
  have hL₁₂s : LocallyProjective K (pullback.snd p₁ p₂) := by
    have h := locallyProjective_comp_closed (pullbackSymmetry p₁ p₂).hom
      (locallyProjective_pullback_fst p₂ p₁ w hp₁)
    simpa only [pullbackSymmetry_hom_comp_fst] using h
  have hc : LocallyProjective K c := by
    have key : ∀ (c' : P₁ ⟶ S) (hc' : c' = p₁ ≫ 𝟙 S), LocallyProjective K (pullback.fst c' p₂ ≫ p₁) := by
      intro c' hc'
      subst hc'
      exact locallyProjective_pullback_comp p₁ (𝟙 S) p₂ hp₁ hp₂
    exact key p₁ (Category.comp_id _).symm
  have hπ₁ : LocallyProjective K π₁ := locallyProjective_pullback_comp (pullback.fst p₁ p₂) p₁ p₃ hL₁₂f hp₃
  have hπ₂ : LocallyProjective K π₂ := by
    have key : ∀ (c' : pullback p₁ p₂ ⟶ S) (hc' : c' = pullback.snd p₁ p₂ ≫ p₂),
        LocallyProjective K (pullback.fst c' p₃ ≫ pullback.snd p₁ p₂) := by
      intro c' hc'
      subst hc'
      exact locallyProjective_pullback_comp (pullback.snd p₁ p₂) p₂ p₃ hL₁₂s hp₃
    exact key c pullback.condition
  have : LocallyOfFiniteType (c ≫ w) := by
    change LocallyOfFiniteType ((pullback.fst p₁ p₂ ≫ p₁) ≫ w)
    rw [Category.assoc]; infer_instance
  have hπ₃ : LocallyProjective K π₃ := by
    have h := locallyProjective_comp_closed (pullbackSymmetry c p₃).hom
      (locallyProjective_pullback_fst p₃ c w hc)
    simpa only [pullbackSymmetry_hom_comp_fst] using h
  refine ⟨i.image, i.toImage, i.imageι ≫ π₁, i.imageι ≫ π₂, i.imageι ≫ π₃, inferInstance, inferInstance,
    inferInstance, inferInstance, locallyProjective_comp_closed _ hπ₁, locallyProjective_comp_closed _ hπ₂,
    locallyProjective_comp_closed _ hπ₃, ?_, ?_, isPullback_toImage_of_section i π₁ j₁ hi₁,
    isPullback_toImage_of_section i π₂ j₂ hi₂, isPullback_toImage_of_section i π₃ j₃ hi₃⟩
  · simp only [π₁, π₂, e, Category.assoc, pullback.condition]
  · simp only [π₂, π₃, e, Category.assoc]
    rw [← pullback.condition, ← pullback.condition (f := c) (g := p₃)]

end WeilConjectures.Etale
end

end
