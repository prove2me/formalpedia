-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.ses0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:57:11.750836+00:00
-- url     : https://prove2.me/submissions/3d66cfba-fd8c-4498-ad46-a60d340a3389

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_53.hex_71.Thm_GlobalTheory_T_filtration_critical_comparison_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Φ' : PDF R C'} {c : IdF Φ'.A}
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution {d : ℕ} (Q : Poly Φ) (E : Frame Φ (d + 1)) (hQ : Q.Crit (fun _ => IdF.bot _) 0) :
    ∃ β : Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A,
      (∀ X, Function.Injective ((jW (E := E) Q (CH.modF Φ.A)).app X).hom) ∧
      (∀ X, Function.Exact ((jW (E := E) Q (CH.modF Φ.A)).app X).hom (β.app X).hom) ∧
      (∀ X, Function.Surjective (β.app X).hom) ∧
      ∀ (X : Pt E) (c c' : ℕ →₀ Φ.A.obj X.T), (∀ k, c' k = c (k + 1)) →
        (β.app X).hom (c.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) =
          c'.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T) := by
  have hT : ∀ r, Q.Crit (fun _ => IdF.top Φ.A) r := fun r T b => ⟨fun _ _ => trivial, fun _ => trivial⟩
  obtain ⟨β, b1, b2, b3, b4⟩ := GlobalTheory.T.filtration_critical_comparison_map Q E (fun _ => IdF.top Φ.A) (fun _ => IdF.bot Φ.A) 0
    (fun _ T x _ => trivial) (hT _) (hT _) hQ hQ
  let q : ∀ T : C, Φ.A.obj T ≃ₗ[R] sqM (IdF.top Φ.A) (IdF.bot Φ.A) T := qE Φ.A
  let β₀ : Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ CH.modF Φ.A :=
    { app := fun X => ModuleCat.ofHom ((q (Q.P X.T)).symm.toLinearMap ∘ₗ (β.app X).hom ∘ₗ (q (Q.P X.T)).toLinearMap)
      naturality := fun {X Y} φ => by
        ext x
        apply (q (Q.P Y.T)).injective
        have h := congrArg (fun f => f.hom (q (Q.P X.T) x)) (β.naturality φ)
        have e1 : ∀ w, q (Q.P Y.T) ((Φ.A.map (Cut.Pmap Q φ)).hom w) =
            ((sq (IdF.top Φ.A) (IdF.bot Φ.A)).map (Cut.Pmap Q φ)).hom (q _ w) := fun w => rfl
        change q (Q.P Y.T) ((q (Q.P Y.T)).symm ((β.app Y).hom (q (Q.P Y.T) ((Φ.A.map (Cut.Pmap Q φ)).hom x)))) =
          q (Q.P Y.T) ((Φ.A.map (Cut.Pmap Q φ)).hom ((q (Q.P X.T)).symm ((β.app X).hom (q (Q.P X.T) x))))
        rw [LinearEquiv.apply_symm_apply, e1, e1, LinearEquiv.apply_symm_apply]
        exact h }
  have hj : ∀ (X : Pt E) (u : Φ.A.obj X.T), ((Functor.whiskerRight (Cut.jNat (E := E) Q) (sq (IdF.top Φ.A) (IdF.bot Φ.A))).app X).hom (q X.T u) =
      q (Q.P X.T) ((Φ.A.map (Q.j X.T)).hom u) := fun X u => rfl
  have hβ : ∀ (X : Pt E) (y : Φ.A.obj (Q.P X.T)), (β₀.app X).hom y = (q (Q.P X.T)).symm ((β.app X).hom (q (Q.P X.T) y)) := fun X y => rfl
  refine ⟨β₀, fun X x y h => ?_, fun X y => ⟨fun hy => ?_, ?_⟩, fun X y => ?_, fun X c c' hc => ?_⟩
  · apply (q X.T).injective
    apply b1 X
    rw [hj, hj]
    exact congrArg (q (Q.P X.T)) h
  · have hy' : (β.app X).hom (q (Q.P X.T) y) = 0 := (LinearEquiv.map_eq_zero_iff (q (Q.P X.T)).symm).1 ((hβ X y).symm.trans hy)
    obtain ⟨u, hu⟩ := (b2 X (q (Q.P X.T) y)).1 hy'
    obtain ⟨w, rfl⟩ := (q X.T).surjective u
    rw [hj] at hu
    exact ⟨w, (q (Q.P X.T)).injective hu⟩
  · rintro ⟨u, rfl⟩
    change (β₀.app X).hom ((Φ.A.map (Q.j X.T)).hom u) = 0
    have h0 := (b2 X (q (Q.P X.T) ((Φ.A.map (Q.j X.T)).hom u))).2 ⟨q X.T u, hj X u⟩
    rw [hβ, h0, map_zero]
  · obtain ⟨z, hz⟩ := b3 X (q (Q.P X.T) y)
    obtain ⟨w, rfl⟩ := (q (Q.P X.T)).surjective z
    exact ⟨w, by rw [hβ, hz, LinearEquiv.symm_apply_apply]⟩
  · rw [hβ, b4 X c c' (q (Q.P X.T) _) (q (Q.P X.T) _) hc rfl rfl, LinearEquiv.symm_apply_apply]
end GlobalTheory.CompanionTheory.LocCmp
