-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FibreCompDimZ_proof_65597af90fd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:55.721651+00:00
-- url     : https://prove2.me/submissions/5492aa9f-b9c1-433d-9c1e-1957886670ec

import Mathlib
import Definitions.hex_ac.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_StatementsFibreCompDimZ
import Definitions.hex_04.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_OfChartPointSecPointSpecChart
import Definitions.hex_c0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_FiniteIntegralClosureCharZero
import Definitions.hex_87.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PFibreCompDimZ
import Theorems.hex_23.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_fibreComponent_dim_eq_cb143c945add
import Theorems.hex_29.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_fibreComponent_dim_succ_le_b9f9102418e7
import Theorems.hex_dc.hex_44.Thm_P2M_GroundTheory_Heights__Heights_ringKrullDim_le_of_fibreComponents_a61df9f7bb47

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial IsDedekindDomain
namespace GroundTheory.Heights₂.Heights
namespace FibreCompDimZ
theorem _root_.solution : FibreCompDimZ.Statement := by
  intro σ _ P hP hPC d p hp hdim W hW
  obtain ⟨m, hm, hall⟩ := fibreComponent_dim_eq hP hPC hp hW
  have h1 := fibreComponent_dim_succ_le hP hPC hp hW
  have h2 := ringKrullDim_le_of_fibreComponents (P := P) (m : WithBot ℕ∞)
    fun q hq W' hW' => (hall q hq W' hW').le
  rw [hm, hdim] at h1
  rw [hdim] at h2
  rw [hm]
  have h1' : m + 1 ≤ d + 1 := by exact_mod_cast h1
  have h2' : d + 1 ≤ m + 1 := by exact_mod_cast h2
  exact_mod_cast (by omega : m = d)
end FibreCompDimZ
end GroundTheory.Heights₂.Heights
