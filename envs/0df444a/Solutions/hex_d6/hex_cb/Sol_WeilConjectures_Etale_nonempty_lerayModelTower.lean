-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_lerayModelTower
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:46.653137+00:00
-- url     : https://prove2.me/submissions/c46e886e-bea3-4180-96b5-7ece5c9514b6

import Mathlib
import Definitions.hex_28.hex_c5.Def_WeilConjectures_Etale_LerayModelTower_RecOn
import Theorems.hex_03.hex_6b.Thm_WeilConjectures_Etale_locallyProjective_pullback_comp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_lerayModelTower`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayCompactificationGraph)

namespace WeilConjectures.Etale

local notation "LCC" => WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed

/-- Existence of a model tower for a composite of three maps -/
theorem _root_.solution {K : Type} [Field K] {X Y₁ Y₂ S P M₃ P₂₃ : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (i₃ : Y₂ ⟶ M₃) (r₃ : M₃ ⟶ S) [IsProper r₃] (j₂₃ : Y₁ ⟶ P₂₃) [IsOpenImmersion j₂₃]
    (p₂₃ : P₂₃ ⟶ S) [IsProper p₂₃] (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂)
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (r₃ ≫ w)] [LocallyOfFiniteType (p₂₃ ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y₁]
    (hp : LocallyProjective K p) (hr₃ : LocallyProjective K r₃) (hp₂₃ : LocallyProjective K p₂₃)
    (h₂₃ : j₂₃ ≫ p₂₃ = (f₂ ≫ i₃) ≫ r₃) (h : j ≫ p = ((f₁ ≫ f₂) ≫ i₃) ≫ r₃) :
    Nonempty (LerayModelTower w j p i₃ r₃ f₁ f₂) := by
  let G₂ := lerayCompactificationGraph w j₂₃ p₂₃ i₃ r₃ f₂ hp₂₃ hr₃ h₂₃
  have hb₂ : G₂.b = (pullback.lift j₂₃ (f₂ ≫ i₃) h₂₃).imageι ≫ pullback.snd p₂₃ r₃ := rfl
  have hfst : LocallyProjective K (pullback.fst p₂₃ r₃ ≫ p₂₃) := by
    have h0 := WeilConjectures.Etale.locallyProjective_pullback_comp p₂₃ (𝟙 S) r₃ hp₂₃ hr₃
    have key : ∀ (g' : P₂₃ ⟶ S), g' = p₂₃ → LocallyProjective K (pullback.fst g' r₃ ≫ p₂₃) →
        LocallyProjective K (pullback.fst p₂₃ r₃ ≫ p₂₃) := by
      rintro g' rfl h; exact h
    exact key _ (Category.comp_id p₂₃) h0
  have hb₂r' : LocallyProjective K
      (((pullback.lift j₂₃ (f₂ ≫ i₃) h₂₃).imageι ≫ pullback.snd p₂₃ r₃) ≫ r₃) := by
    rw [Category.assoc, ← pullback.condition]
    exact LCC _ hfst
  have hb₂r : LocallyProjective K (G₂.b ≫ r₃) := hb₂r'
  have : LocallyOfFiniteType ((G₂.b ≫ r₃) ≫ w) := by rw [Category.assoc]; infer_instance
  have hjp : j ≫ p = (f₁ ≫ G₂.u) ≫ (G₂.b ≫ r₃) := by
    rw [h]
    simp only [Category.assoc]
    rw [reassoc_of% G₂.right]
  let G₁ := lerayCompactificationGraph w j p G₂.u (G₂.b ≫ r₃) f₁ hp hb₂r hjp
  have hβb' : LocallyProjective K
      (((pullback.lift j (f₁ ≫ G₂.u) hjp).imageι ≫ pullback.snd p (G₂.b ≫ r₃)) ≫ G₂.b) := by
    rw [Category.assoc]
    apply LCC
    have h0 := WeilConjectures.Etale.locallyProjective_pullback_comp G₂.b r₃ p G₂.rightProjective hp
    rw [← pullbackSymmetry_hom_comp_fst, Category.assoc]
    exact LCC _ h0
  have hβb : LocallyProjective K (G₁.b ≫ G₂.b) := hβb'
  exact ⟨LerayModelTower.mk G₂.T G₂.u G₂.b G₂.right G₂.rightProjective hb₂r G₁ hβb⟩

end WeilConjectures.Etale
end

end
