-- Prove2me | solution 1 for GlobalTheory.WtInterlace.chiGrid_row_entries_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:20:43.957404+00:00
-- url     : https://prove2.me/submissions/63fc5410-13c0-41a5-98c4-411da869c3d5

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsTopGrid
import Theorems.hex_80.hex_04.Thm_GlobalTheory_FunObj_blockMPlus_bd
import Theorems.hex_e2.hex_08.Thm_GlobalTheory_FunObj_blockM_bd
import Theorems.hex_55.hex_18.Thm_GlobalTheory_FunObj_num_be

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
open GlobalTheory GlobalTheory.WtInterlace
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem solution {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ D.R.m) {x : ℚ} (hx : x ∈ (Γ).blockMPlus l ∪ ({-((Γ).b l : ℚ)} ∪ (Γ).blockM l)) :
    -((Γ).e l : ℚ) - (D.R.t : ℚ) / 2 ≤ x := by
  have ht : (0 : ℚ) ≤ D.R.t := by positivity
  rcases mem_union.1 hx with hx | hx
  · exact (blockMPlus_bd D C τ hx).1
  · rcases mem_union.1 hx with hx | hx
    · rw [mem_singleton.1 hx]; linarith [num_be D C τ h1 h2]
    · linarith [(blockM_bd D C τ hx).1]
