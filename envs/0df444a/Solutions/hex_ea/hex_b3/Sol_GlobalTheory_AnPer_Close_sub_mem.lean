-- Prove2me | solution 1 for GlobalTheory.AnPer.Close.sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:57:24.432955+00:00
-- url     : https://prove2.me/submissions/3bfd7a6e-a853-48f0-a662-9939ac49e213

import Mathlib
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FderivFnCongr
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CommAlgFunctorCoboundaryZeroMemCocyclesOne
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EllFamNontrivial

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
open TopologicalSpace Filter Topology
open GlobalTheory GlobalTheory.AnPer
open CategoryTheory GlobalTheory.CatCoh
variable {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ]
namespace GlobalTheory.AnPer
namespace Close
theorem _root_.solution {W : Opens (Tot I g)} {C : Type} [CommRing C] {J : Ideal C} {ρ₁ ρ₂ : Hol W →+* C}
    (h : Close J ρ₁ ρ₂) (f : Hol W) : ρ₂ f - ρ₁ f ∈ J := by
  induction h with
  | refl => simp
  | @tail b c _ hs ih =>
    obtain ⟨n, hn, -, hρ⟩ := hs
    have e : c f - ρ₁ f = (b f - ρ₁ f) + ∑ a, b (dw a f) * n a := by
      rw [hρ]
      ring
    rw [e]
    exact J.add_mem ih (J.sum_mem fun a _ ↦ J.mul_mem_left _ (hn a))
end Close
end GlobalTheory.AnPer
