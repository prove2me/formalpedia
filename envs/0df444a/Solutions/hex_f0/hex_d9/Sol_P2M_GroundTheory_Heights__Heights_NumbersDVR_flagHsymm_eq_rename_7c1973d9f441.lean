-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_eq_rename_7c1973d9f441
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:26:21.25512+00:00
-- url     : https://prove2.me/submissions/3e085592-3c80-4850-bf6b-a29cfb6620fa

import Mathlib
import Definitions.hex_09.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosure
import Definitions.hex_9c.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagIndependenceAlgebra
import Definitions.hex_a8.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreClosureNumber
import Theorems.hex_4b.hex_83.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_zero_right_82b536c6cc5b
import Theorems.hex_dd.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_zero_succ_15f87ba617c5
import Theorems.hex_a7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagHsymm_succ_succ_b7b4e5b23721
import Theorems.hex_62.hex_31.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_succ_93e5acba33bf
import Theorems.hex_2e.hex_74.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_hsymm_fin_zero_succ_42a52d2191fe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (N n : ℕ) : ∀ (k : ℕ) (hk : k ≤ N) (c : ℕ),
    flagHsymm N n k c = rename (fun i : Fin k => Fin.castAdd n (Fin.castLE hk i)) (hsymm (Fin k) ℤ c)
  | 0, _, 0 => by simp [flagHsymm, hsymm_zero]
  | 0, _, c + 1 => by rw [flagHsymm_zero_succ, hsymm_fin_zero_succ, map_zero]
  | k + 1, _, 0 => by rw [flagHsymm_zero_right, hsymm_zero, map_one]
  | k + 1, hk, c + 1 => by
    rw [flagHsymm_succ_succ, solution N n k (by omega) (c + 1),
      solution N n (k + 1) hk c, hsymm_fin_succ, map_add, map_mul, rename_X, rename_rename]
    have hv : flagVar N n k = X (Fin.castAdd n (Fin.castLE hk (Fin.last k))) := by
      unfold flagVar
      rw [dif_pos (by omega)]
      rfl
    rw [hv]
    exact add_comm _ _
end GroundTheory.Heights₂.Heights.NumbersDVR
