-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.mem_ratFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:29:55.02249+00:00
-- url     : https://prove2.me/submissions/f946921c-928a-4d9c-8a44-3d5dfde88a46

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_d9.hex_c3.Thm_GlobalTheory_ClassRegroup_finG_finPt
import Theorems.hex_bb.hex_21.Thm_GlobalTheory_FunObj_finG_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
namespace GlobalTheory.ClassRegroup
theorem _root_.solution (V : HSp D) (x : GfC V) : x ∈ ratFin V ↔ ∃ γ ∈ GQ V, finPt V γ = x := by
  constructor
  · intro hx
    obtain ⟨γ, hγ, e⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 hx)
    exact ⟨γ, hγ, finG_injective V (by rw [finG_finPt, e])⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact Subgroup.mem_comap.2 (Subgroup.mem_map.2 ⟨γ, hγ, (finG_finPt V γ).symm⟩)
end GlobalTheory.ClassRegroup
