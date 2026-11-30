-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.isPsh_of_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:00.616545+00:00
-- url     : https://prove2.me/submissions/fdc725cb-6594-428c-9aa7-fbc3865e8e2b

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_3e.hex_c6.Thm_ReciprocityTheory_AnForm_P_TailChernBound_base_change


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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.InterpFam
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.InterpFam
theorem _root_.solution {P : LocPot X} (hP : IsPotential A P)
    (h : ∀ j, ∀ y ∈ (A.chart j).target, ∀ w, 0 ≤ leviAt A P j y w) : IsPsh A P := by
  intro x j y hy w
  have h1 := ReciprocityTheory.AnForm.P.TailChernBound.base_change A P hP x ((A.chart j).symm y) ((A.chart j).symm y) j
    ((A.chart j).map_target hy.1) hy.2 (P.mem_U _) w
  rw [(A.chart j).right_inv hy.1] at h1
  rw [h1]
  exact h j y hy.1 w
end GlobalTheory.Mean4O.InterpFam
