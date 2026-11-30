-- Prove2me | solution 1 for SumsDifferences.pushEntropy_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:45.010356+00:00
-- url     : https://prove2.me/submissions/92f8727f-540b-463f-8e12-f5334d674f42

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_b2.hex_5e.Def_SumDifference_EntropyCompute

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι κ α β γ : Type*} [DecidableEq κ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
omit [DecidableEq κ]
namespace SumsDifferences
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} {f : ι → α} {ψ : α → γ}
    (hψ : Set.InjOn ψ (s.image f)) :
    pushEntropy s p (fun i => ψ (f i)) = pushEntropy s p f := by
  classical
  have hkey : ∀ a ∈ s.image f, pushWeight s p (fun i => ψ (f i)) (ψ a) = pushWeight s p f a := by
    intro a ha
    rw [pushWeight, pushWeight]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hi
    exact ⟨fun h => hψ (Finset.mem_image_of_mem f hi) ha h, fun h => by rw [h]⟩
  calc pushEntropy s p (fun i => ψ (f i))
      = ∑ c ∈ (s.image f).image ψ, Real.negMulLog (pushWeight s p (fun i => ψ (f i)) c) := by
        rw [pushEntropy, entropy, Finset.image_image]; rfl
    _ = ∑ a ∈ s.image f, Real.negMulLog (pushWeight s p (fun i => ψ (f i)) (ψ a)) :=
        Finset.sum_image (fun x hx y hy h => hψ hx hy h)
    _ = ∑ a ∈ s.image f, Real.negMulLog (pushWeight s p f a) :=
        Finset.sum_congr rfl fun a ha => by rw [hkey a ha]
    _ = pushEntropy s p f := rfl
end SumsDifferences
