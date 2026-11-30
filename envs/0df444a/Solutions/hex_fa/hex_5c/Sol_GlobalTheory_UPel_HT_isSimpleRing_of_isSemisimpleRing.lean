-- Prove2me | solution 1 for GlobalTheory.UPel.HT.isSimpleRing_of_isSemisimpleRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T23:05:03.516084+00:00
-- url     : https://prove2.me/submissions/84404cdc-5bce-43df-8532-889920eb33e8

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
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
theorem _root_.solution {R : Type} [Ring R] [Nontrivial R] [IsSemisimpleRing R]
    (h : ∀ e : R, (∀ x : R, e * x = x * e) → e * e = e → e = 0 ∨ e = 1) : IsSimpleRing R := by
  classical
  obtain ⟨n, K, d, _, hd, ⟨φ⟩⟩ := IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing R
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact absurd (φ.injective (Subsingleton.elim _ _) : (0 : R) = 1) zero_ne_one
    · exact IsSimpleRing.of_ringEquiv (φ.trans (RingEquiv.piUnique _)).symm inferInstance
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let e : (Π i, Matrix (Fin (d i)) (Fin (d i)) (K i)) := Pi.single i0 1
    have hcen : ∀ x : R, φ.symm e * x = x * φ.symm e := by
      intro x
      apply φ.injective
      rw [map_mul, map_mul, RingEquiv.apply_symm_apply]
      funext i
      by_cases hi : i = i0
      · subst hi; simp [e]
      · simp [e, Pi.single_apply, hi]
    have hid : φ.symm e * φ.symm e = φ.symm e := by
      rw [← map_mul]; congr 1; funext i
      by_cases hi : i = i0
      · subst hi; simp [e]
      · simp [e, Pi.single_apply, hi]
    rcases h _ hcen hid with h0 | h1
    · have := congrFun (congrArg φ h0) i0
      simp [e] at this
    · have := congrFun (congrArg φ h1) i1
      simp [e, Pi.single_apply, h01.symm] at this
end GlobalTheory.UPel.HT
