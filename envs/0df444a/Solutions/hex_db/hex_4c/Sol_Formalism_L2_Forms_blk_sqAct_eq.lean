-- Prove2me | solution 1 for Formalism.L2.Forms.blk_sqAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:29:33.92857+00:00
-- url     : https://prove2.me/submissions/0333e855-8fdc-4aa1-9c17-666c4674c382

import Definitions.hex_11.hex_8c.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrCl
import Definitions.hex_dc.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LowerTieChain
import Definitions.hex_bf.hex_9a.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrProof
import Theorems.hex_ed.hex_e5.Thm_Formalism_L2_Forms_blkRow_eq_blk
import Theorems.hex_b8.hex_c7.Thm_Formalism_L2_Ker_blk_smul
import Theorems.hex_a0.hex_60.Thm_Formalism_L2_Ker_ta_sqActL_coe
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.Forms
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (l : ι → DomWeight n) (g : ι → GL (Fin n) ℂ)
    (Q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    Formalism.MainNotions.product_first_zeroth_parts.blk (fun τ => sqAct ℂ n (l τ) (g τ)) Q =
      (∏ τ, detPow ℂ n (g τ) (l τ).detShift) • blkRow (fun τ => (g τ : Matrix (Fin n) (Fin n) ℂ).transpose) Q := by
  have e : (fun τ => sqAct ℂ n (l τ) (g τ)) = fun τ => ⇑(detPow ℂ n (g τ) (l τ).detShift •
      (Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g τ : Matrix (Fin n) (Fin n) ℂ).transpose).toLinearMap) :=
    funext fun τ => (Formalism.L2.Ker.ta_sqActL_coe _ _).symm
  rw [e, Formalism.L2.Ker.blk_smul, blkRow_eq_blk]
  rfl
end Formalism.L2.Forms
