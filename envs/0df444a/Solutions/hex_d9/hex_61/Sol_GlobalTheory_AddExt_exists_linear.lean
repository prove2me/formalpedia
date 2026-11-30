-- Prove2me | solution 1 for GlobalTheory.AddExt.exists_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:19:22.305536+00:00
-- url     : https://prove2.me/submissions/7cf7dad6-db92-465a-b54a-e78f031b9ec8

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_ff.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFunctionOnMonoidLinear
import Theorems.hex_b1.hex_f5.Thm_GlobalTheory_AddExt_ker_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AddExt
namespace GlobalTheory.AddExt
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (S : Set (ι → ℕ)) (c : (ι → ℕ) → ℝ),
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S ∧ c (x + y) = c x + c y) →
      ∃ κ : ι → ℝ, ∀ x ∈ S, c x = ∑ i, (x i : ℝ) * κ i := by
  intro ι _ S c hS
  classical
  rcases S.eq_empty_or_nonempty with hE | ⟨x0, hx0⟩
  · exact ⟨0, by simp [hE]⟩
  let v : S → ι → ℤ := fun s i => ((s : ι → ℕ) i : ℤ)
  let A : (S →₀ ℤ) →+ (ι → ℤ) := (Finsupp.linearCombination ℤ v).toAddMonoidHom
  let C : (S →₀ ℤ) →+ ℝ := (Finsupp.linearCombination ℤ (fun s : S => c s)).toAddMonoidHom
  have hker : A.ker ≤ C.ker := fun l hl =>
    AddMonoidHom.mem_ker.mpr (ker_le S c hS hx0 l (AddMonoidHom.mem_ker.mp hl))
  letI : DivisibleBy ℝ ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn u => ⟨u / n, by
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      show n • (u / (n : ℝ)) = u
      rw [nsmul_eq_mul]; field_simp⟩
  letI : DivisibleBy ℝ ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift A) (QuotientAddGroup.kerLift_injective A)
    (QuotientAddGroup.lift A.ker C hker)
  refine ⟨fun i => g (Pi.single i 1), fun x hx => ?_⟩
  have h1 := DFunLike.congr_fun hg (QuotientAddGroup.mk (Finsupp.single ⟨x, hx⟩ 1))
  have hA : A (Finsupp.single ⟨x, hx⟩ 1) = ∑ i, ((x i : ℤ)) • (Pi.single i (1:ℤ) : ι → ℤ) := by
    ext j; simp [A, v, Finset.sum_apply, Pi.single_apply]
  have hC : C (Finsupp.single ⟨x, hx⟩ 1) = c x := by simp [C]
  simp only [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk, QuotientAddGroup.lift_mk] at h1
  rw [hA, hC, map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast]
end GlobalTheory.AddExt
