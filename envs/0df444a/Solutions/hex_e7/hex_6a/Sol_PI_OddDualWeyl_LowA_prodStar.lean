-- Prove2me | solution 1 for PI.OddDualWeyl.LowA.prodStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:08:51.079854+00:00
-- url     : https://prove2.me/submissions/ef9d1d5b-c829-4108-bfdb-8aa3a43293a3

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_48.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_MnrUpdateEqZero
import Definitions.hex_2e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_HighestWeightDualOf
import Theorems.hex_7b.hex_e9.Thm_PI_OddDualWeyl_LowA_prod_minors
import Theorems.hex_fa.hex_86.Thm_PI_OddDualWeyl_LowA_sum_expo
import Theorems.hex_00.hex_ca.Thm_PI_OddDualWeyl_LowA_pm_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl PI.OddDualWeyl.LowA
variable {R : Type*} [CommRing R]
namespace PI.OddDualWeyl.LowA
theorem _root_.solution {m : ℕ} (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) (σ : Equiv.Perm (Fin (m + 1)))
    (D : Fin (m + 1) → MvPolynomial (Fin (m + 1) × Fin (m + 1)) R) (u : Fin (m + 1) → R)
    (hu : ∀ s, u s = 1 ∨ u s = -1)
    (hD : ∀ s : Fin (m + 1), D s = C (u s) * (genM R (m + 1)).det ^ s.val *
      pMinor R σ (m + 1 - 1 - s.val) (by omega)) :
    ∃ U : R, (U = 1 ∨ U = -1) ∧
      ∏ s, D s ^ (nuOf (lamStar lam) s - nuNext (nuOf (lamStar lam)) s) =
        C U * (genM R (m + 1)).det ^ expM lam * pw R σ (nuOf lam) := by
  refine ⟨∏ s, u s ^ (PI.OddDualWeyl.nuOf (PI.OddDualWeyl.lamStar lam) s - PI.OddDualWeyl.nuNext (PI.OddDualWeyl.nuOf (PI.OddDualWeyl.lamStar lam)) s),
    pm_prod _ _ _ hu, ?_⟩
  simp_rw [hD, mul_pow, Finset.prod_mul_distrib, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, sum_expo lam hlam, prod_minors lam hlam σ]
  simp only [map_prod, map_pow]
end PI.OddDualWeyl.LowA
