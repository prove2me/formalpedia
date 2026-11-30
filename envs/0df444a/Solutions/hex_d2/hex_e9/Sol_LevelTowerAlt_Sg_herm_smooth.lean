-- Prove2me | solution 1 for LevelTowerAlt.Sg.herm_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:45:45.609392+00:00
-- url     : https://prove2.me/submissions/040c0899-a3a6-4319-88e4-1005f8951bcc

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_61.hex_f8.Thm_LevelTowerAlt_Sg_MS_const
import Theorems.hex_f6.hex_bd.Thm_LevelTowerAlt_Sg_MS_inv
import Theorems.hex_72.hex_7c.Thm_LevelTowerAlt_Sg_MS_real
import Theorems.hex_b3.hex_99.Thm_LevelTowerAlt_Sg_MS_ct
import Theorems.hex_4d.hex_19.Thm_LevelTowerAlt_Sg_det_ne
import Theorems.hex_b2.hex_2d.Thm_LevelTowerAlt_Sg_lft_sandwich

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
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}
variable {P : (Fin n → ℂ) → Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} {H : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
namespace LevelTowerAlt.Sg
theorem _root_.solution (hP : MS ℂ U P) (hK : K.det ≠ 0)
    (he : ∀ t ∈ U, P t * H t * (P t)ᴴ - (P t * H t * (P t)ᴴ)ᵀ = K) : MS ℝ U H := by
  have hQ : MS ℝ U (fun t => fromCols (P t) (P t)ᴴᵀ) := by
    rintro i (j | j)
    · exact hP.real i j
    · exact hP.real.ct j i
  have hL : MS ℝ U (fun t => lft (P t)) :=
    (MS.const _).mul (hQ.inv fun t ht => det_ne (H := H t) (by rw [he t ht]; exact hK))
  intro i j
  refine (((hL.mul (MS.const K)).mul hL.ct) i j).congr fun t ht => ?_
  show H t i j = (lft (P t) * K * (lft (P t))ᴴ) i j
  rw [← he t ht, lft_sandwich (by rw [he t ht]; exact hK)]
end LevelTowerAlt.Sg
