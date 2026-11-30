-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.good_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:30:51.910254+00:00
-- url     : https://prove2.me/submissions/be915d5b-b243-43e5-aed7-0c85e64decc1

import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg
import Definitions.hex_1f.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_MeasurableLift
import Definitions.hex_d7.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AeEqCosetAvgOfMemInvariantSubspace
import Theorems.hex_c3.hex_51.Thm_PositivityTheory_KB_SpectralGap_PGap_u_inv
import Theorems.hex_6e.hex_a7.Thm_PositivityTheory_KB_SpectralGap_PGap_u_meas
import Theorems.hex_a9.hex_2b.Thm_PositivityTheory_KB_SpectralGap_PGap_u_int_iff
import Theorems.hex_df.hex_64.Thm_PositivityTheory_KB_SpectralGap_PGap_int_iff_inv
import Theorems.hex_7e.hex_25.Thm_PositivityTheory_KB_SpectralGap_PGap_avg_sq_le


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
  {μ : Measure S} [μ.IsMulLeftInvariant] {j : Λ →* S}
  (hU : Unfold) (hj : Function.Injective j) {B : Subgroup Λ} {DB : Set S}
  (hDB : IsFundamentalDomain (B.map j) DB μ)
include hU hj hDB
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {E : Subgroup Λ} (hBE : B ≤ E) (hi : (B.subgroupOf E).index ≠ 0) {DE : Set S}
    (hDE : IsFundamentalDomain (E.map j) DE μ) {u : S → ℝ} (hu : Good j B μ DB u) :
    Good j B μ DB (avg j B E u) := by
  obtain ⟨hm, hinv, hL⟩ := hu
  have hmA : Measurable (avg j B E u) := u_meas μ hU hj hBE hi hm
  have hEinv : LInv j E (avg j B E u) := u_inv μ hU hj hBE hi hinv
  have hBinv : LInv j B (avg j B E u) := fun γ hγ x => hEinv γ (hBE hγ) x
  refine ⟨hmA, hBinv, ?_⟩
  have hsq : IntegrableOn (fun y => u y ^ 2) DB μ := hL.integrable_sq
  have hsqinv : LInv j B (fun y => u y ^ 2) := by
    intro γ hγ x
    simp only [hinv γ hγ x]
  have hsqm : Measurable (fun y => u y ^ 2) := hm.pow_const 2
  have h1 : IntegrableOn (avg j B E fun y => |u y ^ 2|) DE μ :=
    (u_int_iff μ hU hj hBE hi hDE hDB hsqm hsqinv).1 hsq
  have habs : (fun y => |u y ^ 2|) = fun y => u y ^ 2 := funext fun y => abs_of_nonneg (sq_nonneg _)
  rw [habs] at h1
  have h2 : IntegrableOn (fun x => avg j B E u x ^ 2) DE μ := by
    refine Integrable.mono' h1 (hmA.pow_const 2).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact avg_sq_le j hi u x
  have hsqE : LInv j E (fun x => avg j B E u x ^ 2) := by
    intro γ hγ x
    simp only [hEinv γ hγ x]
  have h3 : IntegrableOn (fun x => avg j B E u x ^ 2) DB μ :=
    (int_iff_inv μ hU hj hBE hi hDE hDB (hmA.pow_const 2) hsqE).2 h2
  exact (memLp_two_iff_integrable_sq hmA.aestronglyMeasurable).2 h3
end PositivityTheory.KB.SpectralGap.PGap
