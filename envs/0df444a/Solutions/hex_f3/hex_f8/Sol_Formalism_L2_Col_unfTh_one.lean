-- Prove2me | solution 1 for Formalism.L2.Col.unfTh_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:54:20.199068+00:00
-- url     : https://prove2.me/submissions/b1de56f5-b77d-4f92-b0d5-2075730e41ec

import Definitions.hex_78.hex_93.Def_Formalism_LocalToGlobal_Columns_Record
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Theorems.hex_c5.hex_f5.Thm_Formalism_L2_Col_jetC_zero
import Theorems.hex_e5.hex_f6.Thm_Formalism_L2_Ker_jetMap_one
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
variable {X : Fields}
namespace Formalism.L2.Col
theorem _root_.solution (σ₀ : X.K →+* ℂ) (cD : X.Tau → ℂ) {a b : ℕ} (Θ : VCx X.Tau a b → ℂ) :
    unfTh σ₀ cD Θ (fun _ : FrS X σ₀ a => (1 : ℂ)) = fun _ => Θ 0 := by
  have h : (fun _ : FrS X σ₀ a => (1 : ℂ)) = polFn σ₀ a 1 := by
    funext y
    rw [polFn_apply, map_one]
  rw [h, unfTh_polFn, jetMap_one, jetC_zero]
  funext y'
  rw [polFn_apply, eval_C]
end Formalism.L2.Col
