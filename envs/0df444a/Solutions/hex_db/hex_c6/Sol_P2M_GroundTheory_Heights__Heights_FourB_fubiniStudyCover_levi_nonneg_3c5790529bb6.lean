-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_fubiniStudyCover_levi_nonneg_3c5790529bb6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:35.068368+00:00
-- url     : https://prove2.me/submissions/b4a23362-c75b-41ff-9fea-7d88098b7194

import Mathlib
import Definitions.hex_d7.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_Statements
import Definitions.hex_df.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsFSDensity
import Definitions.hex_57.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsChartPartition
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_0e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyCoverMass
import Theorems.hex_11.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFSPot_contDiff_c175fc8be40f
import Theorems.hex_b5.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_local_a1ecadf89026
import Theorems.hex_80.hex_94.Thm_P2M_GroundTheory_Heights__Heights_FourB_coverFS_contDiffAt_47897cdc341e
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace GroundTheory.Heights₂.Heights.FourB
theorem _root_.solution (hFS : FubiniStudyChartDensity.Statement) {e : ℕ} {X : Type}
    [TopologicalSpace X] {A : FinHolAtlas e X} {P : LocPot X} {q : X → Fin e → ℂ} {M₀ : Set X}
    {Δ : Set (Fin e → ℂ)} {d : ℕ} (hH : FubiniStudyCoverMass.Hyp A P q M₀ Δ d) (x : X)
    (j : Fin A.n) {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (hx : (A.chart j).symm y ∈ P.U x) (hm : (A.chart j).symm y ∈ M₀) (w : Fin e → ℂ) :
    0 ≤ levi (P.φ x ∘ (A.chart j).symm) y w := by
  obtain ⟨hτ, G, hG, hev⟩ := coverFS_local hH x j hy hx hm
  have hg : ContDiffAt ℝ 2 (fun y' => (G y').re) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y hG.restrictScalars.contDiffAt
  have hsum : (fun y' => (coverFSPot e ∘ (q ∘ (A.chart j).symm)) y' + (G y').re) =
      fun y' => (coverFSPot e ∘ (q ∘ (A.chart j).symm)) y' + 1 * (G y').re := by
    funext y'; rw [one_mul]
  rw [levi_congr hev, hsum, levi_add_smul 1 (coverFS_contDiffAt hτ) hg, levi_re_analytic hG,
    mul_zero, add_zero, levi_comp w hτ (coverFSPot_contDiff e).contDiffAt]
  exact (hFS e _ _).1
end GroundTheory.Heights₂.Heights.FourB
