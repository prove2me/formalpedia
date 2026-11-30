-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership.E_mem_clo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:29:11.937794+00:00
-- url     : https://prove2.me/submissions/83a06a7f-a7b8-4884-83d3-cdbe80f6b1c2

import Definitions.hex_c3.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapValA
import Definitions.hex_aa.hex_b7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapVal
import Theorems.hex_b5.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliClosureMembership_actM_mem_clo
import Theorems.hex_60.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_cpart_sum
import Theorems.hex_f1.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inG_cpart1
import Theorems.hex_be.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_ta_inG_cpart2
import Theorems.hex_10.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_add
import Theorems.hex_85.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_single
import Theorems.hex_b2.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_smul
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {V : Submodule ℂ D} {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (a b : Fin n) {x : D}
    (hx : (x : H) ∈ clo V ε σ) : ((E a b x : D) : H) ∈ clo V ε σ := by
  have hs : S7.cpart1 ε (Matrix.single a b 1) + Complex.I • S7.cpart2 ε (Matrix.single a b 1) =
      Matrix.single a b 1 := LemK.ta_cpart_sum ε _
  rw [← SmDerA.actM_single E a b, ← hs, SmDerA.actM_add, SmDerA.actM_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul]
  exact add_mem (actM_mem_clo hσ hD (LemK.ta_inG_cpart1 ε _) hx)
    (Submodule.smul_mem _ _ (actM_mem_clo hσ hD (LemK.ta_inG_cpart2 ε _) hx))
end ReciprocityTheory.ChartRestriction.DS.Lap.CapelliClosureMembership
