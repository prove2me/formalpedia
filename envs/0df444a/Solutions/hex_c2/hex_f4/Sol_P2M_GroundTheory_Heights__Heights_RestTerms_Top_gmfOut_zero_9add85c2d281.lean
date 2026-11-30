-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_RestTerms_Top_gmfOut_zero_9add85c2d281
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T05:29:49.145043+00:00
-- url     : https://prove2.me/submissions/7d3cc19f-7003-4065-bc13-0f30ec809c1f

import Mathlib
import Definitions.hex_15.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_Expand
import Definitions.hex_e3.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_BlockValue
import Theorems.hex_ae.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Top_blockOut_rect_2840281a3f1e
import Theorems.hex_da.hex_36.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Top_blockOut_eq_zero_of_lt_04912f758c1d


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
open GroundTheory.Heights₂.Heights.RestTerms
open GroundTheory.Heights₂.Heights.RestTerms.Top
open MvPolynomial Finset
noncomputable section
namespace GroundTheory.Heights₂.Heights.RestTerms.Top
theorem _root_.solution (f r a : ℕ) (c : SmallBlock) (κ : ℚ) :
    gmfOut f r a c κ 0 (f * (r * a)) =
      C ((Nat.multinomial Finset.univ (fun _ : Fin f => r * a) : ℚ) *
        (blockCoeff 0 (r * a) (rectangle r a) * κ) ^ f) := by
  rw [gmfOut, Finset.sum_eq_single (fun _ : Fin f => r * a)]
  · simp only [Pi.zero_apply]
    rw [Finset.prod_congr rfl fun σ _ => by rw [blockOut_rect r a c κ 0 (r * a) (by simp)]]
    simp only [blockEmb, rename_C, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [smul_eq_C_mul, ← C_pow, ← C_mul]
  · intro m hm hne
    obtain ⟨σ, hσ⟩ : ∃ σ, m σ < r * a := by
      by_contra hcon
      push Not at hcon
      apply hne
      rw [Finset.mem_piAntidiag] at hm
      have hle : ∀ σ ∈ (Finset.univ : Finset (Fin f)), (fun _ => r * a) σ ≤ m σ :=
        fun σ _ => hcon σ
      have hsum : ∑ σ : Fin f, (fun _ => r * a) σ = ∑ σ, m σ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hm.1]
      funext σ
      exact ((Finset.sum_eq_sum_iff_of_le hle).mp hsum σ (Finset.mem_univ σ)).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ σ), smul_zero]
    rw [Pi.zero_apply, blockOut_eq_zero_of_lt r a c κ 0 (m σ) (by omega), map_zero]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_piAntidiag]
    refine ⟨by simp, fun i _ => Finset.mem_univ i⟩
end GroundTheory.Heights₂.Heights.RestTerms.Top
