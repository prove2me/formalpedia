-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.aeval_mem_of_stable_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:01:56.436809+00:00
-- url     : https://prove2.me/submissions/2ca862ec-79ca-4c4e-8e98-a725c8f2a383

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
import Theorems.hex_b3.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_aeval_induction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {X' : Type*} [AddCommGroup X'] [Module ℂ X']
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {A : Module.End ℂ X'} {G : Submodule ℂ X'} (hG : ∀ x ∈ G, A x ∈ G) (p : ℂ[X]) :
    ∀ x ∈ G, aeval A p x ∈ G := by
  refine aeval_induction A (fun S => ∀ x ∈ G, S x ∈ G) ?_ ?_ ?_ p
  · intro a x hx; exact G.smul_mem a hx
  · intro S T hS hT x hx; exact G.add_mem (hS x hx) (hT x hx)
  · intro S hS x hx; exact hS _ (hG x hx)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
