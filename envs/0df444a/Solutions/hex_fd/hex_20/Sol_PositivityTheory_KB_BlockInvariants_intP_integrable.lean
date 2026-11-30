-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.intP_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:35.134072+00:00
-- url     : https://prove2.me/submissions/0f844511-4170-4eba-b044-3b1aa1b986b5

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_5a.hex_d0.Thm_PositivityTheory_KB_BlockInvariants_simplex_mem
import Theorems.hex_70.hex_9d.Thm_PositivityTheory_KB_BlockInvariants_simplex_compact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} {ω : Form (HS L N) q} (hω : ContinuousOn ω (Pos L N)) (y : Fin (q + 1) → Pos L N) :
    IntegrableOn (fun t : Fin q → ℝ => ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1))
      fun j => (y j.succ).1 - (y 0).1) {t : Fin q → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1} := by
  apply ContinuousOn.integrableOn_compact simplex_compact
  have ha : Continuous (fun t : Fin q → ℝ => (y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1)) := by
    fun_prop
  have hc : ContinuousOn (fun t : Fin q → ℝ => ω ((y 0).1 + ∑ j, t j • ((y j.succ).1 - (y 0).1)))
      {t : Fin q → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1} :=
    hω.comp ha.continuousOn (fun t ht => simplex_mem (fun j => (y j).2) ht)
  exact (continuous_eval_const (fun j => (y j.succ).1 - (y 0).1)).comp_continuousOn hc
end PositivityTheory.KB.BlockInvariants
