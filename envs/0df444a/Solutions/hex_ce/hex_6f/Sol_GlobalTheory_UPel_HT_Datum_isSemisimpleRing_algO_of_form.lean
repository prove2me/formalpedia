-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.isSemisimpleRing_algO_of_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:07:52.933921+00:00
-- url     : https://prove2.me/submissions/8f8d33d2-2874-4f2e-935b-2bbc205ee5ac

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_4d.hex_14.Thm_GlobalTheory_UPel_HT_Datum_exists_of_mem_algO
import Theorems.hex_e6.hex_ae.Thm_GlobalTheory_UPel_HT_Datum_actQ_mem_algO
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_UPel_HT_Datum_adjE_adjE
import Theorems.hex_a1.hex_6a.Thm_GlobalTheory_UPel_HT_Datum_adjE_smul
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
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) (φ : D.VQ → D.VQ → ℝ)
    (hpos : ∀ u, u ≠ 0 → 0 < φ u u)
    (hadj : ∀ (x : D.O) (u w : D.VQ), φ (D.actQ x u) w = φ u (D.actQ (D.star x).unop w))
    (hl : ∀ (q : ℚ) (u w : D.VQ), φ (q • u) w = q * φ u w)
    (hr : ∀ (q : ℚ) (u w : D.VQ), φ u (q • w) = q * φ u w) : IsSemisimpleRing D.algO := by

  have hB : ∀ h ∈ D.algO, D.adjE h ∈ D.algO ∧ ∀ u w, φ (h u) w = φ u (D.adjE h w) := by
    intro h hh
    obtain ⟨q, x, rfl⟩ := D.exists_of_mem_algO hh
    rw [D.adjE_smul, D.adjE_actQ]
    refine ⟨Subalgebra.smul_mem _ (D.actQ_mem_algO _) q, fun u w => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hl, hr, hadj]
  have h0 : ∀ u, φ u 0 = 0 := fun u => by
    have := hr 0 u 0
    rwa [zero_smul, Rat.cast_zero, zero_mul] at this
  have hzero : ∀ z : Module.End ℚ D.VQ, (∀ u, φ (z u) (z u) = 0) → z = 0 := by
    intro z hz
    refine LinearMap.ext fun u => ?_
    by_contra hne
    exact (hpos _ hne).ne' (hz u)

  have hsq : ∀ z ∈ D.algO, D.adjE z = z → z * z = 0 → z = 0 := by
    intro z hz hs hzz
    apply hzero
    intro u
    rw [(hB z hz).2, hs, ← Module.End.mul_apply, hzz, LinearMap.zero_apply, h0]

  have hnil : ∀ y ∈ D.algO, D.adjE y = y → ∀ j : ℕ, y ^ (2 ^ j) = 0 → y = 0 := by
    intro y hy hs j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply ih
      have hpow : ∀ k : ℕ, D.adjE (y ^ k) = y ^ k := by
        intro k
        induction k with
        | zero => rw [pow_zero, D.adjE_one]
        | succ k ihk => rw [pow_succ, D.adjE_mul, ihk, hs]; exact (pow_mul_comm' y k).symm
      refine hsq _ (Subalgebra.pow_mem _ hy _) (hpow _) ?_
      rw [← pow_add, ← two_mul, ← pow_succ']
      exact hj
  haveI : IsArtinianRing D.algO := IsArtinianRing.of_finite ℚ D.algO
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro g hg
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := D.algO)
  rw [Ideal.jacobson_bot] at hn
  rw [Ideal.mem_bot]
  obtain ⟨hgB, hgadj⟩ := hB g g.2
  let y : D.algO := ⟨D.adjE g, hgB⟩ * g
  have hyJ : y ∈ Ring.jacobson D.algO := Ideal.mul_mem_left _ _ hg
  have hp := Ideal.pow_mem_pow hyJ n
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at hp
  have hys : D.adjE (y : Module.End ℚ D.VQ) = y := by
    show D.adjE (D.adjE g * g) = D.adjE g * g
    rw [D.adjE_mul, D.adjE_adjE]
  have hy0 : (y : Module.End ℚ D.VQ) = 0 := by
    refine hnil _ y.2 hys n ?_
    have h2 : (y : Module.End ℚ D.VQ) ^ n = 0 := by
      have := congrArg Subtype.val hp
      simpa using this
    exact pow_eq_zero_of_le (Nat.lt_two_pow_self).le h2
  apply Subtype.ext
  show (g : Module.End ℚ D.VQ) = 0
  apply hzero
  intro u
  rw [hgadj, ← Module.End.mul_apply]
  have : D.adjE g * g = (y : Module.End ℚ D.VQ) := rfl
  rw [this, hy0, LinearMap.zero_apply, h0]
end Datum
end GlobalTheory.UPel.HT
