-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.exists_infimal_minimizer_of_closed_ball_barrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:45:27.676776+00:00
-- url     : https://prove2.me/submissions/d317b614-1836-417b-97ae-3ad488d1cd24

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_33.hex_6d.Thm_V7_Stage5AboveTwoLowerResume_isCompact_lpNorm_le
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
attribute [local simp] O3.lpNorm_zero



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution
    (kernel : SmoothingKernelData p d) {chi : ℝ} (hchi : 0 < chi)
    (ell : Point d → ℝ) (x : Point d)
    (hp : 1 ≤ p)
    (hcontinuous : Continuous (smoothingCost kernel chi ell x))
    (hbarrier : ∀ v : Point d, chi ≤ lpNorm p v →
      smoothingCost kernel chi ell x 0 < smoothingCost kernel chi ell x v) :
    ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧ lpNorm p v < chi := by
  let ball : Set (Point d) := {v | lpNorm p v ≤ chi}
  have hcompact : IsCompact ball := isCompact_lpNorm_le hp
  have hzeroNorm : lpNorm p (0 : Point d) = 0 :=
    O3.lpNorm_zero (lt_of_lt_of_le zero_lt_one hp)
  have hzero : (0 : Point d) ∈ ball := by
    change lpNorm p (0 : Point d) ≤ chi
    rw [hzeroNorm]
    exact hchi.le
  obtain ⟨v, hvball, hvmin⟩ :=
    hcompact.exists_isMinOn ⟨0, hzero⟩ hcontinuous.continuousOn
  have hvglobal : IsInfimalMinimizer kernel chi ell x v := by
    intro w
    by_cases hw : lpNorm p w ≤ chi
    · exact hvmin hw
    · have hvzero := hvmin hzero
      exact hvzero.trans (hbarrier w (le_of_not_ge hw)).le
  refine ⟨v, hvglobal, lt_of_le_of_ne hvball ?_⟩
  intro heq
  have hstrict := hbarrier v heq.ge
  exact (not_lt_of_ge (hvglobal 0)) hstrict
end V7.Stage5AboveTwoLowerResume
