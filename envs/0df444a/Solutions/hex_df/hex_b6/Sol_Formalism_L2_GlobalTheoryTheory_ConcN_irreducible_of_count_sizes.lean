-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ConcN.irreducible_of_count_sizes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T04:46:32.241103+00:00
-- url     : https://prove2.me/submissions/0dc2054e-ff8f-4b77-89af-72a002c9ea1f

import Definitions.hex_f8.hex_e3.Def_Formalism_LocalToGlobal_GlobalTheory_IrreducibleOfCountSizes
import Definitions.hex_95.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_DominantNumbersEighthOfSharp
import Definitions.hex_b9.hex_dd.Def_Formalism_LocalToGlobal_GlobalTheory_ConcNP
import Theorems.hex_08.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_irreducible_of_share
import Theorems.hex_7a.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_share_from_count_rows
import Theorems.hex_07.hex_43.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_numbers_dominant_large
import Theorems.hex_4a.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_weight_numbers_bound
import Theorems.hex_8e.hex_26.Thm_Formalism_L2_GlobalTheoryTheory_ConcN_epsilon_bound_large_x
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution : IrreducibleOfCountSizes := by
  intro hSF hND ε Cs c hε hε1 hc
  have hW := weight_numbers_bound ε Cs hε hε1
  have hE := epsilon_bound_large_x c hc
  have hNm := numbers_dominant_large hND (3 * Cs + 3) ε hε
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp (hW.and (hE.and hNm))
  refine ⟨x0, fun x hx K _ _ _ I C R f m N g₁ g₂ q₁ d hS1 hS2 hC => ?_⟩
  obtain ⟨hw, he, hn⟩ := hx0 x hx
  obtain ⟨-, hf1, -, -, hN1, -, -⟩ := id hS1
  have hNA : NumbersAt x ε (epsC c N f) (3 * Cs + 3) (Wg f m N g₁ q₁ d) (Wg f m N g₂ q₁ d) :=
    ⟨(Real.exp_pos _).le, he N f hN1 hf1, hw f m N g₁ q₁ d hS1, hw f m N g₂ q₁ d hS2⟩
  exact irreducible_of_share K I C R x ε _ _ _ (share_from_count_rows hSF K I C R _ _ _ hC) (hn _ _ _ hNA)
end Formalism.L2.GlobalTheoryTheory.ConcN
