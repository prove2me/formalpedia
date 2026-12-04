-- Prove2me | solution 1 for GlobalTheory.LogCris.CupModel.degOne_not_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:07:59.227576+00:00
-- url     : https://prove2.me/submissions/7ba8018c-6d2e-4794-ad15-a744769dad65

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration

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
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}
open Polynomial
namespace GlobalTheory.LogCris.CupModel
theorem _root_.solution : ¬ ∃ s : Fin 2 → ∀ {B : CommRingCat.{0}}, lineL.Pt.obj B → Bˣ,
    (∀ α {B B' : CommRingCat.{0}} (φ : B ⟶ B') (y : lineL.Pt.obj B), lineL.In α y →
      s α (lineL.Pt.map φ y) = Units.map φ.hom.toMonoidHom (s α y)) ∧
    ∀ α β {B : CommRingCat.{0}} (y : lineL.Pt.obj B), lineL.In α y → lineL.In β y →
      s α y = degOne.g α β y * s β y := by
  rintro ⟨s, hs, hg⟩
  let κ : (ℚ ⧸ (⊥ : Ideal ℚ)) →+* ℚ := Ideal.Quotient.lift _ (RingHom.id ℚ) fun a ha => ha
  let y0 : lineL.Pt.obj (CommRingCat.of ℚ[X]) := (C.comp κ, Quot.mk _ ![1, X])
  let y1 : lineL.Pt.obj (CommRingCat.of ℚ[X]) := (C.comp κ, Quot.mk _ ![X, 1])
  obtain ⟨c0, -, h0⟩ := Polynomial.isUnit_iff.1 (s 0 y0).isUnit
  obtain ⟨c1, hc1, h1⟩ := Polynomial.isUnit_iff.1 (s 1 y1).isUnit
  have key : ∀ t : ℚˣ, c0 = t * c1 := by
    intro t
    let z : lineL.Pt.obj (CommRingCat.of ℚ) := (κ, Quot.mk _ ![1, (t : ℚ)])
    have e0 : lineL.Pt.map (CommRingCat.ofHom (evalRingHom (t : ℚ))) y0 = z := by
      refine Prod.ext (RingHom.ext fun x => eval_C) (congrArg (Quot.mk _) (funext fun i => ?_))
      fin_cases i <;> simp
    have e1 : lineL.Pt.map (CommRingCat.ofHom (evalRingHom (t⁻¹ : ℚˣ).val)) y1 = z := by
      refine Prod.ext (RingHom.ext fun x => eval_C) (Quot.sound ⟨t, fun i => ?_⟩)
      fin_cases i <;> simp
    have f0 := hs 0 (CommRingCat.ofHom (evalRingHom (t : ℚ))) y0 isUnit_one
    have f1 := hs 1 (CommRingCat.ofHom (evalRingHom (t⁻¹ : ℚˣ).val)) y1 isUnit_one
    rw [e0] at f0
    rw [e1] at f1
    have g := hg 0 1 z isUnit_one t.isUnit
    have r : degOne.g 0 1 z = t * 1⁻¹ := ratio_eq (q := ![1, (t : ℚ)]) t 1 rfl rfl
    have v0 : ((s 0 z : ℚˣ) : ℚ) = c0 := by
      rw [f0]; change eval (t : ℚ) (s 0 y0).val = c0; rw [← h0, eval_C]
    have v1 : ((s 1 z : ℚˣ) : ℚ) = c1 := by
      rw [f1]; change eval (t⁻¹ : ℚˣ).val (s 1 y1).val = c1; rw [← h1, eval_C]
    rw [← v0, ← v1, g, r]; simp
  have a := key 1
  have c := key (-1)
  simp only [Units.val_one, Units.val_neg] at a c
  exact hc1.ne_zero (by linarith)
end GlobalTheory.LogCris.CupModel
