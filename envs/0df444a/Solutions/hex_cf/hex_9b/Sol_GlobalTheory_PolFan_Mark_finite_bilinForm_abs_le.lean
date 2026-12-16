-- Prove2me | solution 1 for GlobalTheory.PolFan.Mark.finite_bilinForm_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T10:28:15.473484+00:00
-- url     : https://prove2.me/submissions/b3b4aac6-1dd8-4ba4-a21f-89dc9633be95

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_bd.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBilinFormAbsLe
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark
theorem _root_.solution (X : Type) [AddCommGroup X] [Module.Finite ℤ X] (B : X → X → ℤ) :
    {x : LinearMap.BilinForm ℤ X | ∀ a b, |x a b| ≤ B a b}.Finite := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
  let Φ : LinearMap.BilinForm ℤ X → (s × s → ℤ) := fun x ab => x ab.1 ab.2
  have hinj : Function.Injective Φ := by
    intro x y hxy
    have h1 : ∀ a ∈ s, ∀ b ∈ s, x a b = y a b := fun a ha b hb => congrFun hxy (⟨a, ha⟩, ⟨b, hb⟩)
    refine LinearMap.ext_on hs (fun a ha => ?_)
    exact LinearMap.ext_on hs (fun b hb => h1 a ha b hb)
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Set.Finite.pi (t := fun ab : s × s => Set.Icc (-B ab.1 ab.2) (B ab.1 ab.2))
    (fun _ => Set.finite_Icc _ _)).subset ?_
  rintro _ ⟨x, hx, rfl⟩ ab _
  exact abs_le.mp (hx ab.1 ab.2)
