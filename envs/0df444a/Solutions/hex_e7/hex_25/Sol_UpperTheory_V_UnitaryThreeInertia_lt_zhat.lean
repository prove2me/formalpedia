-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.lt_zhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:37.119321+00:00
-- url     : https://prove2.me/submissions/341ac5a5-8522-4d2e-85df-a3a994d1e197

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_b8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LtZhat
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right



set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
namespace UpperTheory.V.UnitaryThreeInertia
theorem _root_.solution :
    ∀ {D E E' : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [Group E] [Finite E] [Group E'] (I : Subgroup D) (φ : D),
      (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤ →
      (∀ n : ℕ, 0 < n → ∃ d : D →* Multiplicative (ZMod n), IsLocallyConstant d ∧ (∀ s ∈ I, d s = 1) ∧ d φ = Multiplicative.ofAdd 1) →
      ∀ (q : E →* E') (w' : D →* E') (e : E), IsLocallyConstant w' → (∀ s ∈ I, w' s = 1) → q e = w' φ →
      ∃ w : D →* E, IsLocallyConstant w ∧ (∀ s ∈ I, w s = 1) ∧ q.comp w = w' ∧ ∀ g, w g ∈ Subgroup.zpowers e := by
  intro D E E' _ _ _ _ _ _ I φ hcl hd q w' e hw' hw'I hqe
  obtain ⟨d, hdc, hdI, hdφ⟩ := hd (orderOf e) (orderOf_pos e)
  haveI : NeZero (orderOf e) := ⟨(orderOf_pos e).ne'⟩
  let w : D →* E :=
    { toFun := fun g => e ^ (Multiplicative.toAdd (d g)).val
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, toAdd_mul, ZMod.val_add, pow_mod_orderOf, pow_add] }
  have hwapp : ∀ g, w g = e ^ (Multiplicative.toAdd (d g)).val := fun g => rfl
  have hwc : IsLocallyConstant w := hdc.comp fun x => e ^ (Multiplicative.toAdd x).val
  have hφ : w φ = e := by
    rw [hwapp, hdφ, toAdd_ofAdd, ZMod.val_one_eq_one_mod, pow_mod_orderOf, pow_one]
  have hwI : ∀ s ∈ I, w s = 1 := by
    intro s hs
    rw [hwapp, hdI s hs]
    simp
  refine ⟨w, hwc, hwI, ?_, fun g => by rw [hwapp]; exact Subgroup.npow_mem_zpowers e _⟩
  have hf : IsLocallyConstant fun x => (q (w x))⁻¹ * w' x :=
    IsLocallyConstant.comp₂ (hwc.comp q) hw' fun a b => a⁻¹ * b
  have hclosed : IsClosed ((q.comp w).eqLocus w' : Set D) := by
    have e1 : ((q.comp w).eqLocus w' : Set D) = (fun x => (q (w x))⁻¹ * w' x) ⁻¹' {1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, inv_mul_eq_one]
      exact Iff.rfl
    rw [e1]
    exact (hf.isClopen_fiber 1).isClosed
  have hle : I ⊔ Subgroup.zpowers φ ≤ (q.comp w).eqLocus w' := by
    refine sup_le (fun s hs => ?_) (Subgroup.zpowers_le.2 ?_)
    · show q (w s) = w' s
      rw [hwI s hs, map_one, hw'I s hs]
    · show q (w φ) = w' φ
      rw [hφ, hqe]
  have htop : ⊤ ≤ (q.comp w).eqLocus w' := by
    rw [← hcl]
    exact Subgroup.topologicalClosure_minimal _ hle hclosed
  ext g
  exact htop (Subgroup.mem_top g)
end UpperTheory.V.UnitaryThreeInertia
