-- Prove2me | solution 1 for GlobalTheory.AnDim.analyticDim_singleton_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:41:21.531378+00:00
-- url     : https://prove2.me/submissions/9fdaa516-9035-4ae5-8c22-39c4ec236804

import Mathlib
import Definitions.hex_fe.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedOfIsAnalyticSubset
import Definitions.hex_d5.hex_d0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LogResolutionProjectiveLine_09840aae280abe50
import Definitions.hex_d2.hex_bf.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointDimensionLtProjectiveLine_f9cea2a23bf32842
import Theorems.hex_62.hex_c9.Thm_GlobalTheory_AnDim_hasHoloImm_of_regularLocus
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open GlobalTheory
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt Filter Topology
noncomputable section
open GlobalTheory.AnDim
variable {d : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.AnDim
theorem _root_.solution (A : FinHolAtlas d X) (x : X) : analyticDim A {x} ≤ 0 := by
  refine iSup₂_le fun n hn => ?_
  obtain ⟨U, g, j, hU, ⟨z, hz⟩, hmaps, -, hinj⟩ := hasHoloImm_of_regularLocus le_rfl hn
  have h1 : (A.chart j ∘ g) =ᶠ[𝓝 z] fun _ => A.chart j x := by
    filter_upwards [hU.mem_nhds hz] with w hw
    rw [Function.comp_apply, (hmaps hw).1]
  have h2 := hinj z hz
  rw [h1.fderiv_eq, fderiv_fun_const] at h2
  cases n with
  | zero => simp
  | succ n =>
    have := congrFun (h2 (a₁ := 0) (a₂ := 1) rfl) 0
    simp at this
end GlobalTheory.AnDim
