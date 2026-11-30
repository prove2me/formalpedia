-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.wInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:59.934148+00:00
-- url     : https://prove2.me/submissions/c6c2c1f3-d024-495d-bb7d-0bc887f53b28

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_48.hex_39.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_alt_comp
import Theorems.hex_a3.hex_e0.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_conj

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
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open AlternatingWeights
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : WInv := by
  intro L _ _ N q x u hu
  rw [AT, alt_comp]
  congr 1
  ext Y
  cases h : x.2.2 <;> simp [tmR, tmC_conj _ _ u hu]
end PositivityTheory.KB.BlockInvariants
