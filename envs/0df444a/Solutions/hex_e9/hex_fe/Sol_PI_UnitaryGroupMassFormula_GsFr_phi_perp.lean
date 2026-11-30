-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.phi_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:59:26.058655+00:00
-- url     : https://prove2.me/submissions/4438e64e-17a0-492c-8bbf-457693ec2c70

import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Theorems.hex_32.hex_1b.Thm_PI_UnitaryGroupMassFormula_GsFr_sub_prW_X
import Theorems.hex_5a.hex_63.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_X
import Theorems.hex_b7.hex_b0.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_orth
import Theorems.hex_00.hex_a5.Thm_PI_UnitaryGroupMassFormula_GsFr_Phi_mulVec
import Theorems.hex_01.hex_f0.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_X
import Theorems.hex_d4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_ginv_cancel
import Theorems.hex_49.hex_42.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_sq
import Theorems.hex_8f.hex_2a.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_add_X
import Theorems.hex_a5.hex_ab.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_prW_r
import Theorems.hex_fb.hex_55.Thm_PI_UnitaryGroupMassFormula_GsFr_inv_uh
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem
import Theorems.hex_9e.hex_06.Thm_PI_UnitaryGroupMassFormula_GsFr_sub_wbPart_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section loca2
variable {k r : ℕ}
private lemma herm_GV_lemma {y : B.Mat k r} (hy : y ∈ B.GV k r) (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (y *ᵥ v) (y *ᵥ w) = herm (Hpk k r) v w := by
  have h1 : y * y⁻¹ = 1 := by
    ext i j
    have := congrFun (ginv_cancel hy (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
      using this
  have h2 : y⁻¹ * y = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | exact Matrix.mul_eq_one_comm.1 h1
      | exact Matrix.nonsing_inv_mul y
          (IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h1, Matrix.det_one]))
  have h3 : yᴴ * Hpk k r = Hpk k r * y⁻¹ := by
    rw [inv_uh hy, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hH_sq, Matrix.one_mul]
  unfold herm
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h3,
    Matrix.mul_assoc, h2, Matrix.mul_one]
private lemma herm_bvec_lemma (q : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    herm (Hpk k r) q (bvec (eI k r a)) = q (esI k r a) := by
  have ha := a.isLt
  simp only [herm, bvec, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (eI k r a)]
  · rw [Finset.sum_eq_single (esI k r a)]
    · simp only [Pi.star_apply, Pi.single_eq_same, star_one, one_mul]
      dsimp only [Hpk, eI, esI]
      rw [if_pos ⟨ha, by omega⟩, one_mul]
    · intro j _ hj
      have hj' : (j : ℕ) ≠ 2 * r + k - a := fun h => hj (Fin.ext h)
      have hjl := j.isLt
      dsimp only [Hpk, eI]
      split_ifs <;> first | (exfalso; omega) | simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · intro h
    exact absurd (Finset.mem_univ _) h
end loca2
end PI.UnitaryGroupMassFormula.GsFr
end
end

set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z')
    (D0 : GfBaseD k r z z') {y : B.Mat k r} (hy : y ∈ B.GV k r) (hd : (Zhat k r z z' y).det ≠ 0) {t : ℝ}
    (hom' : omW' k r z z' y = (t : ℂ) • D0.nu') {u : Fin (2 * r + k + 1) → ℂ} (hu : u ∈ D0.U0) :
    herm (Hpk k r) (Phi k r z z' y *ᵥ u) (omW k r z z' y) = 0 := by
  have hsum1 : ∀ (g : Fin (r + 1) → Fin (2 * r + k + 1) → ℂ) (f : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) (∑ c, g c) f = ∑ c, herm (Hpk k r) (g c) f := by
    intro g f
    simp [herm, Matrix.mulVec_sum, dotProduct_sum]
  have hsmul1 : ∀ (c : ℂ) (v f : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) (c • v) f = c * herm (Hpk k r) v f := by
    intro c v f
    simp [herm, Matrix.mulVec_smul, dotProduct_smul]
  have hsum2 : ∀ (v : Fin (2 * r + k + 1) → ℂ) (g : Fin (r + 1) → Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) v (∑ c, g c) = ∑ c, herm (Hpk k r) v (g c) := by
    intro v g
    simp [herm, star_sum, sum_dotProduct]
  have hsmul2 : ∀ (c : ℂ) (v f : Fin (2 * r + k + 1) → ℂ),
      herm (Hpk k r) v (c • f) = star c * herm (Hpk k r) v f := by
    intro c v f
    simp [herm, star_smul, smul_dotProduct]
  set w := y *ᵥ (Lm k r z z' y *ᵥ u) with hw
  have hu' := (D0.isotropic_subspace_eq_primed u).1 hu
  have hLf : ∀ b, herm (Hpk k r) (Lm k r z z' y *ᵥ u) (fvec k r z' b) = 0 := by
    intro b
    have hx0 := lift_X D0 hy hom' hu
    have hsplit : Lm k r z z' y *ᵥ u = u + (Lm k r z z' y *ᵥ u - u) := by abel
    rw [hsplit]
    by_cases hb : b = Fin.last r
    · subst hb
      have hf : fvec k r z' (Fin.last r) = z' + 0 := by simp [fvec]
      rw [hf, herm_add_X hu'.1.1 hz'.1 hx0 (Submodule.zero_mem _)]
      exact hu'.1.2
    · have hf : fvec k r z' b = 0 + fvec k r z' b := by simp
      rw [hf, herm_add_X (q := (0 : Fin (2 * r + k + 1) → ℂ)) hu'.1.1 (fun i _ => rfl) hx0 (fv_X z' b hb)]
      simp [herm]
  have hwx : herm (Hpk k r) w (xcof k r z z' y) = 0 := by
    have hb : ∀ b, herm (Hpk k r) w (y *ᵥ fvec k r z' b) = 0 := fun b => by
      rw [hw, herm_GV_lemma hy]
      exact hLf b
    unfold xcof
    rw [hsum2]
    simp only [hsmul2, hb, mul_zero, Finset.sum_const_zero]
  have hxl : ∀ a : Fin r, xcof k r z z' y (esI k r a) = 0 := by
    intro a
    have ha := a.isLt
    set a' : Fin (r + 1) := ⟨a.val, by omega⟩ with ha'
    have hne : a' ≠ Fin.last r := fun h => by
      have := congrArg Fin.val h
      simp [a'] at this
      omega
    have hf : bvec (eI k r a) = fvec k r z a' := by simp [fvec, a', ha]
    rw [← herm_bvec_lemma (xcof k r z z' y) a, hf]
    have hZ : herm (Hpk k r) (xcof k r z z' y) (fvec k r z a') =
        ((Zhat k r z z' y) * (Zhat k r z z' y).adjugate) a' (Fin.last r) := by
      unfold xcof
      rw [hsum1, Matrix.mul_apply]
      simp only [hsmul1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    rw [hZ, Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]
  have hxw : w - prW k r z w ∈ Xsp k r := sub_prW_X hz (fun a => lift_orth hd u a)
  have hxc : xcof k r z z' y - wbPart k r (xcof k r z z' y) ∈ Xsp k r := sub_wbPart_X hxl
  have hwbI : inWb k r (wbPart k r (xcof k r z z' y)) := fun i hi => by
    unfold wbPart
    rw [if_neg (by omega)]
  have hpm := prW_mem hz w
  have e1 : herm (Hpk k r) w (xcof k r z z' y) =
      herm (Hpk k r) (prW k r z w) (wbPart k r (xcof k r z z' y)) := by
    have := herm_add_X hpm.1 hwbI hxw hxc
    rwa [add_sub_cancel, add_sub_cancel] at this
  have e2 : herm (Hpk k r) (prW k r z w) (xcof k r z z' y) =
      herm (Hpk k r) (prW k r z w) (wbPart k r (xcof k r z z' y)) := by
    have := herm_add_X hpm.1 hwbI (Submodule.zero_mem _) hxc
    rwa [add_zero, add_sub_cancel] at this
  rw [Phi_mulVec, ← hw]
  unfold omW
  rw [herm_prW_r hpm, e2, ← e1, hwx]
end PI.UnitaryGroupMassFormula.GsFr
