-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.exists_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:10:51.514852+00:00
-- url     : https://prove2.me/submissions/2fc1cdb3-a377-4792-81a3-9cba8d8401a6

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_95.hex_94.Thm_GlobalTheory_UPel_HT_Datum_toReal_smul
import Theorems.hex_d7.hex_cd.Thm_GlobalTheory_UPel_HT_Datum_toReal_injective
import Theorems.hex_80.hex_f3.Thm_GlobalTheory_UPel_HT_Datum_toReal_actQ
import Theorems.hex_ce.hex_15.Thm_GlobalTheory_UPel_HT_Datum_ER_actReal
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul



set_option autoImplicit false
open scoped TensorProduct
open NumberField
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) : ∃ φ : D.VQ → D.VQ → ℝ,
  (∀ u, u ≠ 0 → 0 < φ u u) ∧
  (∀ (x : D.O) (u w : D.VQ), φ (D.actQ x u) w = φ u (D.actQ (D.star x).unop w)) ∧
  (∀ (q : ℚ) (u w : D.VQ), φ (q • u) w = q * φ u w) ∧
  (∀ (q : ℚ) (u w : D.VQ), φ u (q • w) = q * φ u w) := by
  obtain ⟨J, -, -, hJpos, hJO, -⟩ := D.dom
  refine ⟨fun u w => D.EF.baseChange ℝ (J (D.toReal u)) (D.toReal w), fun u hu => ?_, fun x u w => ?_,
    fun q u w => ?_, fun q u w => ?_⟩
  · refine hJpos _ fun h => hu (D.toReal_injective ?_)
    rw [h, map_zero]
  · have hc : J ∘ₗ D.actReal x = D.actReal x ∘ₗ J := hJO x (D.actReal x) fun y => rfl
    simp only
    rw [D.toReal_actQ, D.toReal_actQ, ← LinearMap.comp_apply J, hc, LinearMap.comp_apply, D.ER_actReal]
  · simp only
    rw [D.toReal_smul, map_smul, LinearMap.map_smul₂, smul_eq_mul]
  · simp only
    rw [D.toReal_smul, map_smul, smul_eq_mul]
end Datum
end GlobalTheory.UPel.HT
