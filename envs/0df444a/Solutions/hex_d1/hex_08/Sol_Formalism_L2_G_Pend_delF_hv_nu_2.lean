-- Prove2me | solution 2 for Formalism.L2.G.Pend.delF_hv_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:53:10.078765+00:00
-- url     : https://prove2.me/submissions/38ad1e56-ef68-47ed-8cf5-2c1158d2c0f9

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_11.hex_0a.Thm_Formalism_L2_G_Pend_polDel_hv_nu
import Theorems.hex_35.hex_41.Thm_Formalism_L2_G_Pend_delF_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (hh : ∀ v s k, h v s k ≤ NN X.G.P.m X.t j) (f : MvPowerSeries (X.ZA j) Kc) :
    delF X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd X j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven X j v s (x v s) (c v s) (h v s) (hh v s)) f =
      pairD X Kc j (∏ v, ∏ s, if IsOddPos s
        then hvOdd' X Kc j v s (x v s) (cMu X j v s).toNat (fun k => X.colHt v (j + 1) s k.val)
        else hvEven' X Kc j v s (x v s) (c v s) (h v s) (hh v s) *
          (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat) f := by
  rw [delF_apply, polDel_hv_nu]
end Formalism.L2.G.Pend
