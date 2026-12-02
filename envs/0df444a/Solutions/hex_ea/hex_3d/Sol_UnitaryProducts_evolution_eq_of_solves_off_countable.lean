-- Prove2me | solution 1 for UnitaryProducts.evolution_eq_of_solves_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:20.187961+00:00
-- url     : https://prove2.me/submissions/bf0a08fd-836b-481a-8e36-bfeafe7c3764

module
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_bb.hex_75.Def_UnitaryProducts_Evolution_RegulatedExistence

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set Filter MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H U V : ℝ → 𝕄} {T : ℝ}
    (S R : Set ℝ) (hS : S.Countable) (hR : R.Countable)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian)
    (hUc : ContinuousOn U (Icc 0 T)) (hVc : ContinuousOn V (Icc 0 T))
    (hU0 : U 0 = 1) (hV0 : V 0 = 1)
    (hU : ∀ t ∈ Ioo 0 T, t ∉ S → HasDerivWithinAt U (-I • (H t * U t)) (Icc 0 T) t)
    (hV : ∀ t ∈ Ioo 0 T, t ∉ R → HasDerivWithinAt V (-I • (H t * V t)) (Icc 0 T) t) :
    Set.EqOn U V (Icc 0 T) := fun t ht ↦ by
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using
    norm_sub_evolutions_le (η := 0) S R hS hR hH hH hUc hVc hU0 hV0 hU hV
      (fun _ _ _ ↦ by rw [sub_self, norm_zero]) t ht
end UnitaryProducts
