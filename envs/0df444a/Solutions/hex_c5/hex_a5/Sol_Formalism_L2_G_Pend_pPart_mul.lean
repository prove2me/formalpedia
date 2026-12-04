-- Prove2me | solution 1 for Formalism.L2.G.Pend.pPart_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:10.366481+00:00
-- url     : https://prove2.me/submissions/57523b06-0399-4aa9-a71c-41b48844e291

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_7e.hex_8d.Thm_Formalism_L2_G_Pend_ordP_mul
import Theorems.hex_f5.hex_df.Thm_Formalism_L2_G_Pend_gl_det_ne
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra (_root_.Formalism.L2.G.Pend.K0 p) Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution {K : Type} [Field K] (hp0 : (p : K) ≠ 0) (j : ℕ)
    (B B' : ∀ v : X.Pl, GL (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v)) :
    pP X K j (fun v => B v * B' v) = pP X K j B * pP X K j B' := by
  unfold pP
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hS := X.G.P.setting v
  have := hS.frac_alt
  rw [Units.val_mul, Matrix.det_mul, ordP_mul hS.p_unif (gl_det_ne (B v)) (gl_det_ne (B' v)), ← zpow_add₀ hp0]
  congr 1
  ring
end Formalism.L2.G.Pend
