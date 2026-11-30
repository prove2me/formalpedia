-- Prove2me | solution 1 for CompanionTheory.Mirab.finrank_mirabInducedSpace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:12.882142+00:00
-- url     : https://prove2.me/submissions/a371fe00-4257-4576-a634-9236a29b077f

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_36.hex_25.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndIrr
import Definitions.hex_35.hex_43.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndDim
import Definitions.hex_4c.hex_32.Def_CompanionTheory_AutomorphicTheory_MirabolicRestriction_MirabolicInduction_IndFacts
import Theorems.hex_bc.hex_8f.Thm_CompanionTheory_Mirab_finrank_mirabInducedSpace_eq_index
import Theorems.hex_09.hex_f8.Thm_CompanionTheory_Mirab_index_uniSub
import Theorems.hex_19.hex_0e.Thm_CompanionTheory_Mirab_Dim_finrank_mirabInducedSpace_eq_index
import Theorems.hex_79.hex_85.Thm_CompanionTheory_Mirab_Dim_index_uniSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.FiniteGL Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open CompanionTheory CompanionTheory.Mirab
variable {k : Type} [Field k] [Fintype k] (n : ℕ)
namespace CompanionTheory.Mirab
theorem _root_.solution (ψ₀ : AddChar k ℂ) :
    Module.finrank ℂ (MirabInducedSpace n ψ₀) = ∏ i ∈ Finset.Ico 1 (n + 1), (Fintype.card k ^ i - 1) := by
  rw [finrank_mirabInducedSpace_eq_index, index_uniSub]
end CompanionTheory.Mirab
