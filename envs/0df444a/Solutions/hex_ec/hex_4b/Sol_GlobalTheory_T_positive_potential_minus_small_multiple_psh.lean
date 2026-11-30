-- Prove2me | solution 1 for GlobalTheory.T.positive_potential_minus_small_multiple_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:14.292992+00:00
-- url     : https://prove2.me/submissions/763202d3-4d9d-432d-9bef-534f426d8d3f

import Mathlib
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_de.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePshStatement
import Theorems.hex_8e.hex_a1.Thm_GlobalTheory_PosDom_exists_pos_sub_isPsh


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : ReciprocityTheory.AnForm.M.FinHolAtlas e X) (P Om : ReciprocityTheory.AnForm.M.LocPot X), ReciprocityTheory.AnForm.M.IsPotential A P → ReciprocityTheory.AnForm.M.IsPosPot A P → ReciprocityTheory.AnForm.M.IsPotential A Om → ∃ k : ℝ, 0 < k ∧ ReciprocityTheory.AnForm.M.IsPsh A (P + Om.rsmul (-k)) := by
  first | exact @GlobalTheory.PosDom.exists_pos_sub_isPsh | exact GlobalTheory.PosDom.exists_pos_sub_isPsh | (intros; apply GlobalTheory.PosDom.exists_pos_sub_isPsh <;> assumption)
end _root_.GlobalTheory.T
