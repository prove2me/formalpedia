-- Prove2me | solution 1 for Formalism.L2.KerInert.PullbackComparison.iter_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:08:49.186917+00:00
-- url     : https://prove2.me/submissions/dd548cf9-5888-4eef-9b71-3a8b297051f5

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Theorems.hex_5c.hex_71.Thm_Formalism_L2_KerInert_PullbackComparison_sum_coordV
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.PullbackComparison
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MvPolynomial Classical
variable (D : D7) {N N' : ℕ}
namespace Formalism.L2.KerInert.PullbackComparison
theorem _root_.solution (G : VC D N N' → ℂ) (n : ℕ) (z : VC D N N') :
    iteratedFDeriv ℂ n G 0 (fun _ => z) =
      ∑ κ : Fin n → D.what₂.Tau × Fin N' × Fin N,
        (∏ j, cz D z (κ j)) * iteratedFDeriv ℂ n G 0 (fun j => coordV D (κ j)) := by
  have h : (fun _ : Fin n => z) = fun _ => ∑ k, cz D z k • coordV D k := by
    funext _; exact (sum_coordV D z).symm
  rw [h, (iteratedFDeriv ℂ n G 0).map_sum (fun (_ : Fin n) k => cz D z k • coordV D k)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]
end Formalism.L2.KerInert.PullbackComparison
