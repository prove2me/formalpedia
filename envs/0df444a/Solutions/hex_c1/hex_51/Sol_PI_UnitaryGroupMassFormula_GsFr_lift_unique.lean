-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.lift_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:34.942154+00:00
-- url     : https://prove2.me/submissions/fa6278f1-722c-44b0-843f-459a2ac42742

import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Definitions.hex_26.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfIso
import Theorems.hex_34.hex_9b.Thm_PI_UnitaryGroupMassFormula_GsFr_det_ne_of_G
import Theorems.hex_9c.hex_f8.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sum_l
import Theorems.hex_60.hex_09.Thm_PI_UnitaryGroupMassFormula_GsFr_mem_Xsp_iff
import Theorems.hex_36.hex_e2.Thm_PI_UnitaryGroupMassFormula_GsFr_mv_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hz' : C2.StdZ k r z') {y : B.Mat k r}
    (hG : 0 < Gf k r z z' y) {x : Fin (2 * r + k + 1) → ℂ} (hx : x ∈ Xsp k r)
    (horth : ∀ a, herm (Hpk k r) (y *ᵥ x) (fvec k r z a) = 0) : x = 0 := by
  have hx' := (mem_Xsp_iff x).1 hx
  set c : Fin (r + 1) → ℂ := fun b => if h : b.val < r then x (eI k r ⟨b.val, h⟩) else 0 with hc
  have ex : x = ∑ b, c b • fvec k r z' b := by
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i.val < r
    · rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · have e1 : eI k r ⟨i.val, hi⟩ = i := Fin.ext (by simp [eI])
        simp [hc, hi, fvec, e1, bvec]
      · intro b _ hb
        simp only [Pi.smul_apply, smul_eq_mul, hc]
        split_ifs with h
        · have : i ≠ eI k r ⟨b.val, h⟩ := by
            intro e; apply hb; apply Fin.ext; have := congrArg Fin.val e; simp [eI] at this ⊢; omega
          simp [fvec, h, bvec, this]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hx' i (by omega)]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, hc]
      split_ifs with h
      · have : i ≠ eI k r ⟨b.val, h⟩ := by
          intro e; have := congrArg Fin.val e; simp [eI] at this; omega
        simp [fvec, h, bvec, this]
      · simp
  have hZc : Zhat k r z z' y *ᵥ c = 0 := by
    funext a
    have := horth a
    rw [ex, mv_sum] at this
    simp only [mulVec_smul] at this
    rw [hm_sum_l] at this
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun b _ => by simp only [Zhat]; ring
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero (det_ne_of_G hz hz' hG) hZc
  rw [ex, hc0]
  simp
end PI.UnitaryGroupMassFormula.GsFr
