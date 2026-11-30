-- Prove2me | solution 1 for LevelTowerAlt.Sg.MS.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:41.120823+00:00
-- url     : https://prove2.me/submissions/81613075-e87d-48d6-af11-f01e585e5049

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {X : Type} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {U : Set X} {l m p : Type}
namespace LevelTowerAlt.Sg
namespace MS
theorem _root_.solution [Fintype m] [DecidableEq m] {A : X → Matrix m m ℂ} (hA : MS 𝕜 U A) (h : ∀ t ∈ U, (A t).det ≠ 0) :
    MS 𝕜 U (fun t => (A t)⁻¹) := fun i j => by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, Matrix.adjugate_apply]
  refine (hA.det.inv h).mul (MS.det fun a b => ?_)
  by_cases hab : a = j
  · subst hab
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne hab]
    exact hA a b
end MS
end LevelTowerAlt.Sg
