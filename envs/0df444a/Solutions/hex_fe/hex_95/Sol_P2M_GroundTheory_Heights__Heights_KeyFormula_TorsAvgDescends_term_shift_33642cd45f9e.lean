-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_term_shift_33642cd45f9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:24:16.447075+00:00
-- url     : https://prove2.me/submissions/ea0941b0-74b4-4aa6-8c9a-335ed85d312a

import Mathlib
import Definitions.hex_98.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_TorsionAverage
import Definitions.hex_0c.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PTorsAvgDescends
import Theorems.hex_c1.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_latVec_add_ed5c75a7edc0
import Theorems.hex_05.hex_da.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_ne_zero_f638619cb253
import Theorems.hex_52.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_KeyFormula_TorsAvgDescends_autL_cocycle_1abb6fc03a65

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.KeyFormula
open Complex Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
open RigSymForm
variable (P : RigSymForm ℂ)
namespace GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
theorem _root_.solution {N m : ℕ} (hm : (m : ℂ) ≠ 0) (F : P.Fn) (u v u₀ v₀ : Fin P.g → ℤ)
    (z : Fin P.g → ℂ) :
    term P N m F u v (z + (m : ℂ)⁻¹ • P.latVec u₀ v₀) =
      P.autL N u₀ v₀ ((m : ℂ) • z) * term P N m F (u + u₀) (v + v₀) z := by
  unfold term
  have e1 : (m : ℂ) • (z + (m : ℂ)⁻¹ • P.latVec u₀ v₀) = (m : ℂ) • z + P.latVec u₀ v₀ := by
    rw [smul_add, smul_inv_smul₀ hm]
  have e2 : z + (m : ℂ)⁻¹ • P.latVec u₀ v₀ + (m : ℂ)⁻¹ • P.latVec u v =
      z + (m : ℂ)⁻¹ • P.latVec (u + u₀) (v + v₀) := by
    rw [latVec_add, smul_add]; abel
  rw [e1, e2, autL_cocycle P N u v u₀ v₀ ((m : ℂ) • z)]
  have h1 := autL_ne_zero P N u v ((m : ℂ) • z + P.latVec u₀ v₀)
  have h2 := autL_ne_zero P N u₀ v₀ ((m : ℂ) • z)
  field_simp
end GroundTheory.Heights₂.Heights.KeyFormula.TorsAvgDescends
