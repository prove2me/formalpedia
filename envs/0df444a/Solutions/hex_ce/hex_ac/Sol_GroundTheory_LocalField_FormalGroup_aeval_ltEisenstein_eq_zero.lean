-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.aeval_ltEisenstein_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:01.806163+00:00
-- url     : https://prove2.me/submissions/5d1e8ab8-e1e0-4d97-abcc-7f2cdf655a46

import Mathlib
import Definitions.hex_f6.hex_70.Def_GroundTheory_LocalFields_LubinTatePoints
import Definitions.hex_50.hex_55.Def_GroundTheory_LocalFields_Eisenstein
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Theorems.hex_d2.hex_15.Thm_GroundTheory_LocalField_FormalGroup_ltPolyIter_succ
import Theorems.hex_f1.hex_63.Thm_GroundTheory_LocalField_FormalGroup_aeval_ltPoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Polynomial
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {L : Type*} [Field L] [Algebra K L] {n : ℕ} {z : L}
    (h1 : aeval z ((ltPolyIter π (n + 1)).map (algebraMap 𝒪[K] K)) = 0)
    (h0 : aeval z ((ltPolyIter π n).map (algebraMap 𝒪[K] K)) ≠ 0) :
    aeval z ((ltEisenstein π n).map (algebraMap 𝒪[K] K)) = 0 := by
  have hq := one_lt_card_residueField' K
  set μ := aeval z ((ltPolyIter π n).map (algebraMap 𝒪[K] K))
  rw [ltPolyIter_succ, Polynomial.map_comp, aeval_comp, aeval_ltPoly] at h1
  have h2 : μ * (algebraMap K L (π : K) + μ ^ (Nat.card 𝓀[K] - 1)) = 0 := by
    rw [mul_add, ← pow_succ', Nat.sub_add_cancel hq.le, mul_comm]
    exact h1
  have h3 := (mul_eq_zero.mp h2).resolve_left h0
  rw [ltEisenstein, Polynomial.map_add, map_C, Polynomial.map_pow, map_add, aeval_C, map_pow]
  exact h3
end GroundTheory.LocalField.FormalGroup
