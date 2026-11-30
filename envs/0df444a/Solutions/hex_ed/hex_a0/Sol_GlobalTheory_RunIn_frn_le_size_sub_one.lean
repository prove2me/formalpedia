-- Prove2me | solution 1 for GlobalTheory.RunIn.frn_le_size_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:26:07.661208+00:00
-- url     : https://prove2.me/submissions/622380cc-acd8-4047-aedf-cf93d28df541

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_ea.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogLeOfLePowMulPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn
namespace GlobalTheory.RunIn
theorem _root_.solution {D : D7} {j : ℕ} (w : WeightFamilies.Wt D j) :
    ((D.R.f * D.R.r * w.n : ℕ) : ℝ) ≤ w.size - 1 := by
  unfold WeightFamilies.Wt.size
  have h1 : (0 : ℝ) ≤ ∑ τ, (∑ i, (w.aP τ i : ℝ) + ∑ i, (w.aM τ i : ℝ)) := by positivity
  have h2 : (1 : ℝ) ≤ ((max (D.R.sigW j).2 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
  have h3 : (D.R.f : ℝ) * 1 * D.R.r * w.n ≤ D.R.f * ((max (D.R.sigW j).2 1 : ℕ) : ℝ) * D.R.r * w.n := by
    gcongr
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith
end GlobalTheory.RunIn
