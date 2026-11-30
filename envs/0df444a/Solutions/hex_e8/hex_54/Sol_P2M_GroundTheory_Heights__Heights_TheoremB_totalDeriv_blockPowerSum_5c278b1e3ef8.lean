-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_blockPowerSum_5c278b1e3ef8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:26:30.330813+00:00
-- url     : https://prove2.me/submissions/136d273e-d812-475a-bfb0-d3fb1dd21bf5

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_fb.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Imports
import Definitions.hex_fb.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PTotFormula
import Theorems.hex_9b.hex_70.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_totalDeriv_apply_b8947f1326ab
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (τ σ : Fin d.f) (k : ℕ) :
    totalDeriv d τ (RestTerms.blockPowerSum d.f d.N k σ) =
      if σ = τ then C (k : ℚ) * RestTerms.blockPowerSum d.f d.N (k - 1) τ else 0 := by
  classical
  rw [totalDeriv_apply]
  simp only [RestTerms.blockPowerSum, map_sum, Derivation.leibniz_pow, pderiv_X]
  split_ifs with h
  · subst h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul, smul_eq_mul]
    · intro b _ hb
      simp [hb]
    · simp
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun i' _ => ?_
    have : ((σ, i') : Fin d.f × Fin d.N) ≠ (τ, i) := fun e => h (congrArg Prod.fst e)
    simp [this]
end GroundTheory.Heights₂.Heights.TheoremB
