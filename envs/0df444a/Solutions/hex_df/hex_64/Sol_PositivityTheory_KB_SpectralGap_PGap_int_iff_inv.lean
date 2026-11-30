-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.int_iff_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:20:38.951792+00:00
-- url     : https://prove2.me/submissions/5f374bcc-ab7f-4c8d-baad-aced9601393d

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Theorems.hex_f8.hex_47.Thm_PositivityTheory_KB_SpectralGap_PGap_u_id
import Theorems.hex_a9.hex_2b.Thm_PositivityTheory_KB_SpectralGap_PGap_u_int_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Countable Λ] [Group S] [MeasurableSpace S] [MeasurableMul S]
  (μ : Measure S) [μ.IsMulLeftInvariant] {j : Λ →* S}
  (hU : Unfold) (hj : Function.Injective j) {B K : Subgroup Λ} (hBK : B ≤ K)
  (hi : (B.subgroupOf K).index ≠ 0)
include μ hU hj hBK hi
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {D D' : Set S} (hD : IsFundamentalDomain (K.map j) D μ)
    (hD' : IsFundamentalDomain (B.map j) D' μ) {u : S → ℝ} (hm : Measurable u) (hu : LInv j K u) :
    IntegrableOn u D' μ ↔ IntegrableOn u D μ := by
  have hB : LInv j B u := fun γ hγ x => hu γ (hBK hγ) x
  have habs : LInv j K (fun y => |u y|) := by
    intro γ hγ x
    simp only [hu γ hγ x]
  rw [u_int_iff μ hU hj hBK hi hD hD' hm hB, u_id μ hU hj hBK hi habs]
  unfold IntegrableOn
  simp_rw [← Real.norm_eq_abs]
  exact integrable_norm_iff hm.aestronglyMeasurable
end PositivityTheory.KB.SpectralGap.PGap
