-- Prove2me | solution 1 for GlobalTheory.WtInterlaceC.low_mem_weightX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:17:46.497789+00:00
-- url     : https://prove2.me/submissions/192a0fff-addf-4a65-9434-8920d3f196f8

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_SignedHC_mem_block
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.WtInterlaceC
theorem _root_.solution : -((Γ).e D.R.m : ℚ) - (D.R.t : ℚ) / 2 ∈ (Γ).weightX D.R.m := by
  have hm2 := D.R.two_le_m
  have et : ((Γ).t : ℚ) = D.R.t := rfl
  refine GridData.mem_weightX.2 (Or.inr (Or.inr (Or.inr ⟨D.R.m, by omega, le_rfl, mem_block.2 ⟨(Γ).t, by omega, ?_⟩⟩)))
  push_cast
  rw [et]
  ring
end GlobalTheory.WtInterlaceC
