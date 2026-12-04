-- Prove2me | solution 1 for GlobalTheory.FunObj.cloud_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:58:53.579395+00:00
-- url     : https://prove2.me/submissions/24726324-a966-4c93-a1e9-e8d0703f3b1b

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_69.hex_b6.Thm_GlobalTheory_FunObj_num_cloud
import Theorems.hex_94.hex_21.Thm_GlobalTheory_FunObj_v_lt_a
import Theorems.hex_8c.hex_eb.Thm_GlobalTheory_SignedHC_GridData_mem_cloud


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
theorem _root_.solution {x : ℚ} (hx : x ∈ (Γ).cloud) : -((Γ).b 1 : ℚ) < x ∧ x < (Γ).a (Γ).m := by
  obtain ⟨i, h1, h2, rfl⟩ := GridData.mem_cloud.1 hx
  exact ⟨by linarith [num_cloud D C τ h1 h2], v_lt_a D C τ h1 h2⟩
end GlobalTheory.FunObj
