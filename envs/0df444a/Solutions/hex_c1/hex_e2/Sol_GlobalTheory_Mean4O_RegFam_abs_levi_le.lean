-- Prove2me | solution 1 for GlobalTheory.Mean4O.RegFam.abs_levi_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:10:33.797038+00:00
-- url     : https://prove2.me/submissions/82c11865-8da0-4295-ac78-35b66ef94133

import Mathlib
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtSubConst
import Theorems.hex_2a.hex_27.Thm_GlobalTheory_Mean4O_RegFam_levi_nonneg
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_Mean4O_Deg_smooth_const
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_35.hex_3d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_exists_psh_chern_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RegFam
open GlobalTheory.Mean4O.Deg (leviAt_add leviAt_rsmul leviAt_const smooth_const)
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable [CompactSpace X] [T2Space X]
namespace GlobalTheory.Mean4O.RegFam
theorem _root_.solution {Om L : LocPot X} (hO : IsPotential A Om) (hp : IsPosPot A Om) (hL : IsPotential A L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, |leviAt A L j y w| ≤ C * leviAt A Om j y w := by
  obtain ⟨C, hC, h1, h2⟩ := ReciprocityTheory.AnForm.P.TailBoundAlt.exists_psh_chern_bound A Om L hO hp hL
  refine ⟨C, hC, fun j y hy w => ?_⟩
  have a := levi_nonneg h1 j hy w
  have b := levi_nonneg h2 j hy w
  rw [leviAt_add A (isPotentialRsmul A _ _ hO) hL j hy, leviAt_rsmul] at a
  rw [leviAt_add A (isPotentialRsmul A _ _ hO) (isPotentialRsmul A _ _ hL) j hy, leviAt_rsmul, leviAt_rsmul] at b
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.Mean4O.RegFam
