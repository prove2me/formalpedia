-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.relLiftOf_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:36.997374+00:00
-- url     : https://prove2.me/submissions/30be4fd9-7618-4fcd-9adb-94df012c285c

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_fd.hex_6f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_RelLiftOf
import Theorems.hex_67.hex_65.Thm_CrystallineSemistableComparison_Onto_RelativeFormLift_d_extZ
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory.CatH (face toLast)
universe w v u
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open RelativeFormLift
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : RelLiftOf := by
  intro hS hO K _ W Z q i _ a n y hy
  have hQ : Cosieve (On q i) := (hS K W Z W q i i).2.1
  have hQ' : Cosieve ((⊤ : ObjectProperty (Thick (smFun Z q))) ⊓ On q i) :=
    fun _ _ f h => ⟨trivial, hQ f h.2⟩
  have h : ∀ T, (⊤ : ObjectProperty (Thick (smFun W (i ≫ q)))) T →
      ((⊤ : ObjectProperty (Thick (smFun Z q))) ⊓ On q i) ((smS i rfl).G.obj T) := fun T _ =>
    ⟨trivial, ((hS K W Z W q i i).2.2.2.2.2 T).1
      ⟨pullback.lift (pt (γ := dividedPowersBot K) (p := 0) (q := i ≫ q) (κ := Ideal.Quotient.mk ⊥) T)
        (pt (γ := dividedPowersBot K) (p := 0) (q := i ≫ q) (κ := Ideal.Quotient.mk ⊥) T) rfl,
        pullback.lift_snd _ _ _⟩⟩
  have hbij := hO K W Z q i ⊤ ⊤ h (fun _ _ => trivial) a n
  obtain ⟨⟨z₀, hz₀⟩, hy0⟩ := Submodule.Quotient.mk_surjective
    (((CH.cx (G q a)).B n).submoduleOf ((CH.cx (G q a)).Z n)) (show (CH.cx (G q a)).H n from y)
  have hz₀' : CH.d (G q a) n z₀ = 0 := hz₀
  subst hy0
  set w₀ := (CH.Mor.restrict (G q a) ((⊤ : ObjectProperty (Thick (smFun Z q))) ⊓ On q i).ι).pullC n z₀ with hw
  have hw₀ : CH.d _ n w₀ = 0 := by rw [hw, CH.Mor.d_pullC, hz₀', map_zero]
  have e1 : (morV i rfl a h).pull n ((CH.cx _).cls w₀ hw₀) =
      (CH.Mor.restrict (G (i ≫ q) a) (⊤ : ObjectProperty (Thick (smFun W (i ≫ q)))).ι).pull n
        (pullH i rfl a n (Submodule.Quotient.mk ⟨z₀, hz₀⟩)) := rfl
  have e2 : (morV i rfl a h).pull n ((CH.cx _).cls w₀ hw₀) = 0 := by
    rw [e1, hy, map_zero]
  have e3 : (CH.cx _).cls w₀ hw₀ = 0 := hbij.1 (by rw [e2, map_zero])
  have e4 : w₀ ∈ (CH.cx (((⊤ : ObjectProperty (Thick (smFun Z q))) ⊓ On q i).ι ⋙ G q a)).B n :=
    (Submodule.Quotient.mk_eq_zero (((CH.cx _).B n).submoduleOf ((CH.cx _).Z n))
      (x := (⟨w₀, hw₀⟩ : (CH.cx (((⊤ : ObjectProperty (Thick (smFun Z q))) ⊓ On q i).ι ⋙ G q a)).Z n))).1 e3
  cases n with
  | zero =>
    have e5 : w₀ = 0 := (Submodule.mem_bot K).1 e4
    refine ⟨z₀, hz₀', fun s hs => ?_, rfl⟩
    exact congrFun e5 (liftS hQ' s ⟨trivial, hs⟩)
  | succ m =>
    obtain ⟨b', hb'⟩ := e4
    have hz : CH.d (G q a) (m + 1) (z₀ - CH.d (G q a) m (extZ (G q a) hQ' b')) = 0 := by
      rw [map_sub, hz₀', CH.d_d, sub_zero]
    refine ⟨z₀ - CH.d (G q a) m (extZ (G q a) hQ' b'), hz, fun s hs => ?_, ?_⟩
    · change z₀ s - CH.d (G q a) m (extZ (G q a) hQ' b') s = 0
      rw [d_extZ (G q a) hQ' b' s ⟨trivial, hs⟩]
      rw [hb']
      exact sub_self _
    · show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq]
      refine ⟨-extZ (G q a) hQ' b', ?_⟩
      rw [map_neg]
      change -(CH.d (G q a) m (extZ (G q a) hQ' b')) = (z₀ - CH.d (G q a) m (extZ (G q a) hQ' b')) - z₀
      abel
end CrystallineSemistableComparison.Onto
