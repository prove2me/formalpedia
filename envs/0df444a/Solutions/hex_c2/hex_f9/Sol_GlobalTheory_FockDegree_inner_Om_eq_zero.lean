-- Prove2me | solution 1 for GlobalTheory.FockDegree.inner_Om_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:39:14.342641+00:00
-- url     : https://prove2.me/submissions/55ed9065-ca6d-4785-b498-08d2ee0af10e

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
import Theorems.hex_37.hex_56.Thm_GlobalTheory_FockDegree_inner_eq_zero_of_deriv
import Theorems.hex_17.hex_50.Thm_GlobalTheory_FockDegree_I_Jm_mem
import Theorems.hex_69.hex_91.Thm_GlobalTheory_FockDegree_commute_expt
import Theorems.hex_81.hex_26.Thm_GlobalTheory_FockDegree_omAct_I_Jm_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
namespace GlobalTheory.FockDegree
theorem _root_.solution {p q r s : ℕ} {T0 : GrpData (p * r + q * s) (p * s + q * r)}
    {T1 : GrpData p q} {T2 : GrpData r s} (F : FockData T0 T1 T2) (k : T0.G) (hk : k ∈ T0.Kset)
    {d d' : ℕ} (hd : d' ≠ d) (R : Pol p q r s) (hR : R ∈ homog (Ix p q × Ix r s) d')
    (P : Pol p q r s) (hP : P ∈ homog (Ix p q × Ix r s) d) :
    inner ℂ (F.ι R) (F.Om k (F.ι P)) = 0 := by
  refine inner_eq_zero_of_deriv (fun t => F.Om (T0.expt (t • (Complex.I • Jm _ _))))
    (fun t x => F.isom _ x) ?_ (F.Om k) ?_ _ _
    ((d' : ℝ) + (Fintype.card (Ln p q r s) : ℝ) / 2)
    ((d : ℝ) + (Fintype.card (Ln p q r s) : ℝ) / 2) ?_ ?_ ?_
  · intro t x
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← T0.expt_add _ (I_Jm_mem _ _),
      add_neg_cancel, zero_smul, T0.expt_zero, map_one]
    rfl
  · intro t x
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, commute_expt T0 k hk, map_mul]
    rfl
  · intro h
    exact hd (by exact_mod_cast add_right_cancel h)
  · have := F.der _ (I_Jm_mem _ _) R
    rwa [omAct_I_Jm_homog p q r s d' R hR, map_smul] at this
  · have := F.der _ (I_Jm_mem _ _) P
    rwa [omAct_I_Jm_homog p q r s d P hP, map_smul] at this
end GlobalTheory.FockDegree
