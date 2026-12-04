-- Prove2me | solution 1 for Formalism.L2.Forms.blkRow_ten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:02:17.134491+00:00
-- url     : https://prove2.me/submissions/d1ef86b8-f746-4096-8323-a933e9e1eeda

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Theorems.hex_3c.hex_be.Thm_Formalism_L2_Forms_blkRow_rename


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Matrix MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Forms
theorem _root_.solution (K : ι → Matrix (Fin n) (Fin n) ℂ) (f : ι → MvPolynomial (Fin n × Fin n) ℂ) :
    blkRow K (Formalism.MainNotions.product_first_zeroth_parts.ten f) = Formalism.MainNotions.product_first_zeroth_parts.ten (fun τ => Formalism.GradedWeylDivisibility.rowAct ℂ (K τ) (f τ)) := by
  unfold Formalism.MainNotions.product_first_zeroth_parts.ten
  rw [map_prod]
  exact Finset.prod_congr rfl fun τ _ => blkRow_rename K τ (f τ)
end Formalism.L2.Forms
