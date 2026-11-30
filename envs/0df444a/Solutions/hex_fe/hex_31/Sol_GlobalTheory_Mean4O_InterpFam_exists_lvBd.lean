-- Prove2me | solution 1 for GlobalTheory.Mean4O.InterpFam.exists_lvBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:04.60802+00:00
-- url     : https://prove2.me/submissions/9576d15f-c179-433e-899c-53b476ff4d3c

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_a2.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwiceDifferentiableOfPotential
import Theorems.hex_45.hex_4b.Thm_GlobalTheory_Mean4O_InterpFam_twice_differentiable_of_potential
import Theorems.hex_21.hex_68.Thm_ReciprocityTheory_AnForm_P_TailChernBound_exists_levi_nonneg_chern_bound
import Theorems.hex_15.hex_8a.Thm_ReciprocityTheory_AnForm_P_TailChernBound_levi_lin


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
theorem _root_.solution [CompactSpace X] {Om P : LocPot X} (hOm : IsPotential A Om) (hpos : IsPosPot A Om)
    (hP : IsPotential A P) : ∃ K : ℝ, 0 ≤ K ∧ LvBd A Om K P := by
  obtain ⟨C, hC, h⟩ := ReciprocityTheory.AnForm.P.TailChernBound.exists_levi_nonneg_chern_bound A Om P hOm hpos hP
  refine ⟨C, hC, fun j y hy w => ?_⟩
  have key : ∀ ε : ℝ, (∀ a : ℝ, -|a| ≤ ε * a) → 0 ≤ C * leviAt A Om j y w + ε * leviAt A P j y w := by
    intro ε hε
    have h1 := h ε hε ((A.chart j).symm y) j y ⟨hy, Om.mem_U _, P.mem_U _⟩ w
    have h2 := ReciprocityTheory.AnForm.P.TailChernBound.levi_lin C ε (twice_differentiable_of_potential hOm hy) (twice_differentiable_of_potential hP hy) w
    exact h1.trans_eq h2
  have h1 := key 1 fun a => by linarith [neg_abs_le a]
  have h2 := key (-1) fun a => by linarith [le_abs_self a]
  rw [abs_le]
  constructor <;> linarith
end GlobalTheory.Mean4O.InterpFam
