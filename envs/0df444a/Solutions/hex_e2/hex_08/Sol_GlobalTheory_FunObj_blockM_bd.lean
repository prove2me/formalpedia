-- Prove2me | solution 1 for GlobalTheory.FunObj.blockM_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:14:43.188939+00:00
-- url     : https://prove2.me/submissions/692c71fb-4728-49dd-8305-fa176cfe201d

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution {l : ℕ} {x : ℚ} (h : x ∈ (Γ).blockM l) :
    -((Γ).e l : ℚ) - ((D.R.t : ℚ) - 1) / 2 ≤ x ∧ x ≤ -((Γ).e l : ℚ) + ((D.R.t : ℚ) - 1) / 2 := by
  have := abs_le.1 (abs_sub_le_of_mem_block h)
  have e : ((Γ).t : ℚ) = D.R.t := rfl
  rw [e] at this
  constructor <;> linarith [this.1, this.2]
end GlobalTheory.FunObj
