-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_HeightLimitIdentity_proof_0c85e9331722
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:44.795388+00:00
-- url     : https://prove2.me/submissions/936fb1e8-33f9-4c37-a120-feaad06a4fe5

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_24.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_SingleDecompIsHomDecomp
import Theorems.hex_2a.hex_88.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_singleDecomp_isHomDecomp_0f5a17fdd176
import Theorems.hex_33.hex_67.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_restTot_singleDecomp_a655fa9a648e
import Theorems.hex_d1.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_card_lowerIdx_filter_a0a03cdb191e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset Filter Topology
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace HeightLimitIdentity
theorem _root_.solution (h83 : HeightTauIdentity.Statement) (hSh : ShFormula.Statement)
    (hTot : TotFormula.Statement) : HeightLimitIdentity.Statement := by
  intro d S hI hH B0 A0 b0 hA hb τ Q hQ hint
  set F := RestTerms.blockPowerSum d.f d.N 1 τ * Q with hF
  have hdec := singleDecomp_isHomDecomp d τ Q hQ
  have key := h83 d S hI B0 A0 b0 hA hb F (singleDecomp d τ Q) hdec
  rw [restTot_singleDecomp, hH τ Q hQ] at key
  have hsh : shSum d F = d.j := by
    unfold shSum
    rw [Finset.sum_eq_single τ]
    · rw [hSh d τ F _ hdec.1 hdec.2.1 hdec.2.2]
      have h1 : 1 ∈ Icc 1 d.N := by
        have := d.two_le_N
        simp; omega
      rw [Finset.sum_eq_single_of_mem 1 h1]
      · have hl : lowerPowerSum d (1 - 1) τ = (d.j : XPoly d) := by
          simp [lowerPowerSum, card_lowerIdx_filter]
        have hj : ((d.j : XPoly d)) * Q = d.j • Q := (nsmul_eq_mul _ _).symm
        simp only [singleDecomp, if_true, Nat.cast_one, one_mul, hl, hj, map_nsmul, hint]
        simp
      · intro k _ hk
        simp [singleDecomp, hk]
    · intro σ _ hσ
      rw [hSh d σ F _ hdec.1 hdec.2.1 hdec.2.2]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [singleDecomp, hσ]
    · simp
  have htot : totSum d F = d.N := by
    unfold totSum
    rw [Finset.sum_eq_single τ]
    · rw [hTot d τ F _ hdec.1 hdec.2.1 hdec.2.2]
      simp [singleDecomp, hint]
    · intro σ _ hσ
      rw [hTot d σ F _ hdec.1 hdec.2.1 hdec.2.2]
      simp [singleDecomp, hσ]
    · simp
  rw [hsh, htot] at key
  have hv := S.vol_pos
  rw [key]
  push_cast
  field_simp
  ring
end HeightLimitIdentity
end GroundTheory.Heights₂.Heights.TheoremB
