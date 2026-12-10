-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_tied_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:07:28.377484+00:00
-- url     : https://prove2.me/submissions/bb156c29-1c21-49cf-895e-de69968ee431

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_df.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_irreducible_of_count_sizes
import Theorems.hex_7e.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_tied_count_arithmetic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ConcN
open Formalism Formalism.LFunctionChainParameters Formalism.L2.Col Formalism.L2.GlobalTheoryTheory.FamCol
namespace Formalism.L2.GlobalTheoryTheory.ConcN
theorem _root_.solution : IrreducibleOfCompatibleSizes := by
  intro hSF hB hND ε Cs c hε hε1 hc
  obtain ⟨x0, hx0⟩ := irreducible_of_count_sizes hSF hND ε Cs c hε hε1 hc
  exact ⟨x0, fun x hx K _ _ _ I C R k _ HH _ _ _ e₁ e₂ f m N g₁ g₂ q₁ d hS1 hS2 hT =>
    hx0 x hx K I C R f m N g₁ g₂ q₁ d hS1 hS2 (tied_count_arithmetic hB K I C R k HH e₁ e₂ _ _ _ hT)⟩
end Formalism.L2.GlobalTheoryTheory.ConcN
