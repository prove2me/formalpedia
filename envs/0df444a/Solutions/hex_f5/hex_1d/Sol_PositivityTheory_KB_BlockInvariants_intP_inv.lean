-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.intP_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:42:51.570243+00:00
-- url     : https://prove2.me/submissions/7510eec4-3575-41d1-b186-6ad00a4b7f7f

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_5a.hex_d0.Thm_PositivityTheory_KB_BlockInvariants_simplex_mem
import Theorems.hex_d6.hex_2b.Thm_PositivityTheory_KB_BlockInvariants_simplex_meas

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
theorem _root_.solution {q : ℕ} {ω : Form (HS L N) q} (hω : ∀ g, FInv ω g) (g : Gp L N) (y : Fin (q + 1) → Pos L N) :
    intP ω (fun j => g • y j) = intP ω y := by
  have hs : ∀ p : Pos L N, ((g • p : Pos L N) : HS L N) = actL g p.1 := fun p => rfl
  unfold intP intS
  refine MeasureTheory.setIntegral_congr_fun simplex_meas fun t ht => ?_
  simp only [hs]
  have hmem := simplex_mem (fun j => (y j).2) ht
  have hF := hω g
  unfold FInv at hF
  have h1 := hF _ hmem
  rw [← h1]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, map_add, map_sum, map_sub, map_smul,
    Function.comp_def]
end PositivityTheory.KB.BlockInvariants
