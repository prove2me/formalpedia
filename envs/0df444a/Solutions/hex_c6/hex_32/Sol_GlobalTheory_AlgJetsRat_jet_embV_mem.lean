-- Prove2me | solution 1 for GlobalTheory.AlgJetsRat.jet_embV_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:21:29.053465+00:00
-- url     : https://prove2.me/submissions/6e1eea2e-4cae-4119-9ac5-44e3c86bb39c

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport
import Definitions.hex_48.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicJetsOfAlgebraicTaylor
import Theorems.hex_2f.hex_70.Thm_GlobalTheory_JetTransport_embT_mem
import Theorems.hex_dd.hex_c1.Thm_GlobalTheory_JetTransport_iFD_coord
import Theorems.hex_d6.hex_ae.Thm_GlobalTheory_JetTransport_mlin_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.AlgJetsRat
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.AlgJetsRat
theorem _root_.solution (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (F : VC D N N' → ℂ) (hF : ContDiff ℂ ⊤ F)
    (hT : ∀ α, taylor D F α ∈ Qbar) {m : ℕ} (A : Fin m → Matrix (Fin N') (Fin N) D.host.E) :
    iteratedFDeriv ℂ m F 0 (fun j => embV D (tor0 D cc δ) (A j)) ∈ Qbar := by
  rw [GlobalTheory.JetTransport.mlin_expand]
  refine IntermediateField.sum_mem _ fun f _ => IntermediateField.mul_mem _ ?_ ?_
  · exact IntermediateField.prod_mem _ fun j _ => GlobalTheory.JetTransport.embT_mem _ _
  · rw [GlobalTheory.JetTransport.iFD_coord F hF f]
    refine IntermediateField.mul_mem _ (IntermediateField.prod_mem _ fun i _ => ?_) (hT _)
    exact IntermediateField.natCast_mem _ _
end GlobalTheory.AlgJetsRat
