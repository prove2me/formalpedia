-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_proof_273359d53f3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:22.876209+00:00
-- url     : https://prove2.me/submissions/3452cac1-bfa7-4807-8f90-d10bd9192b9b

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_e4.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PPlueckerExpand
import Theorems.hex_40.hex_08.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_intCast_97d484aef614
import Theorems.hex_18.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_finsetSum_867751656043
import Theorems.hex_b8.hex_90.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_PlueckerExpand_isValueAt_finsetProd_a41a7fe4f40f
import Theorems.hex_d3.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_intCast_d9a03a96e525
import Theorems.hex_87.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_mul_7ea2eb35845c
import Theorems.hex_eb.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_unique_af4c004703e6
import Theorems.hex_9d.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_zero__738b22789901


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
namespace PlueckerExpand
theorem _root_.solution : PlueckerExpand.Statement := by
  intro K _ ι _ Ω _ E _ _ y c b N r φ bfr z V A Az hz hV hA
  choose v0 hv0 hVeq using fun q => (hV q).2
  set P : ℂ := ∏ k, z ⟨k, c k⟩ ^ b k with hP
  refine ⟨fun q hq => ?_, fun q σ => ?_, ?_⟩
  · have h0 : φ (bfr ∘ q) = 0 := φ.map_eq_zero_of_not_injective _ fun hinj => hq fun a a' h => hinj (by simp [h])
    have hval : IsValueAt y (φ (bfr ∘ q) * twistFactor y c b) z 0 := by
      rw [h0, zero_mul]; exact LineFlag.isValueAt_zero' y z
    rw [hVeq q, LineFlag.isValueAt_unique hz (hv0 q) hval, zero_mul]
  · have hperm : φ (bfr ∘ (q ∘ σ)) * twistFactor y c b =
        ((Equiv.Perm.sign σ : ℤ) : Ω) * (φ (bfr ∘ q) * twistFactor y c b) := by
      rw [show bfr ∘ (q ∘ σ) = (bfr ∘ q) ∘ σ from rfl, φ.map_perm, Units.smul_def, zsmul_eq_mul, mul_assoc]
    have hval := LineFlag.isValueAt_mul (PlueckerExpand.isValueAt_intCast y z (Equiv.Perm.sign σ : ℤ)) (hv0 q)
    rw [← hperm] at hval
    rw [hVeq (q ∘ σ), hVeq q, LineFlag.isValueAt_unique hz (hv0 (q ∘ σ)) hval, mul_assoc]
  · refine ⟨∑ q, (∏ a, Az (q a) a) * v0 q, ?_, ?_⟩
    · have hexp : φ (fun a => ∑ q, A q a • bfr q) = ∑ q : Fin r → Fin N, (∏ a, A (q a) a) * φ (bfr ∘ q) := by
        have := φ.toMultilinearMap.map_sum (fun a q => A q a • bfr q)
        simp only [AlternatingMap.coe_multilinearMap] at this
        rw [this]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h2 := φ.toMultilinearMap.map_smul_univ (fun a => A (q a) a) (fun a => bfr (q a))
        simp only [AlternatingMap.coe_multilinearMap, smul_eq_mul] at h2
        exact h2
      rw [hexp, Finset.sum_mul]
      refine PlueckerExpand.isValueAt_finsetSum y z _ _ _ fun q => ?_
      rw [mul_assoc]
      exact LineFlag.isValueAt_mul
        (PlueckerExpand.isValueAt_finsetProd y z _ _ _ fun a => hA (q a) a) (hv0 q)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hVeq q]; ring
end PlueckerExpand
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
