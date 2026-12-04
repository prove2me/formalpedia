-- Prove2me | solution 1 for Formalism.L2.G.Pend.vtOddDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:03:54.270201+00:00
-- url     : https://prove2.me/submissions/f222175e-0818-4610-9c15-38cf897cdf17

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_fe.hex_65.Thm_Formalism_L2_G_Pend_nuv_low
import Theorems.hex_ed.hex_70.Thm_Formalism_L2_G_Pend_nuv_high
import Theorems.hex_a2.hex_ed.Thm_Formalism_L2_G_Pend_vtG_deg
import Theorems.hex_e4.hex_08.Thm_Formalism_L2_G_Pend_sum_kap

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
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (m₀ : ℕ) (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (G : (X.Pj j).Xsp) (hG : G ∈ (X.Pj j).Vtup) (v : X.Pl) (s : Fin (X.G.P.n' v)) (ho : IsOddPos s) :
    ∃ d : ℕ, (d : ℤ) = (NN X.G.P.m X.t j : ℤ) * cMu X j v s - szMu X j v s ∧
      IsWeightedHomogeneous (wBk X j v s) G d := by
  cases j with
  | zero =>
    exact ⟨_, sum_kap X X.G.P.m X.G.P.lam0 0 (rankJ X 0) (fun v s i => nuv_low X 0 v s i.val i.isLt) v s ho,
      vtG_deg X X.G.P.m X.G.P.lam0 v s G hG⟩
  | succ j =>
    have hlam : ∀ v s (i : Fin (X.G.P.m + (j + 1) * (X.Fl.t + 1) + 1)), X.nuv v (j + 1 + 1) s (i.val + 1) =
        liftWt X.Fl.t X.G.P.m (X.G.P.lam0 v s) (fun i => X.Fl.w v i s) (j + 1) i + X.Fl.w v (j + 1 + 1) s := by
      intro v s i
      unfold liftWt
      split_ifs with h
      · exact nuv_low X (j + 1) v s i.val h
      · refine nuv_high X (j + 1) v s i.val h ?_
        have := i.isLt
        have h2 := NN_le X (j + 1)
        have h3 : (X.Fl.Pj (j + 1)).m + 1 = NN X.G.P.m X.t (j + 1) := rankJ X (j + 1)
        have h4 : (X.Fl.Pj (j + 1)).m = X.G.P.m + (j + 1) * (X.Fl.t + 1) := rfl
        omega
    exact ⟨_, sum_kap X (X.G.P.m + (j + 1) * (X.Fl.t + 1))
        (fun v s => liftWt X.Fl.t X.G.P.m (X.G.P.lam0 v s) (fun i => X.Fl.w v i s) (j + 1)) (j + 1) (rankJ X (j + 1)) hlam v s ho,
      vtG_deg X (X.G.P.m + (j + 1) * (X.Fl.t + 1))
        (fun v s => liftWt X.Fl.t X.G.P.m (X.G.P.lam0 v s) (fun i => X.Fl.w v i s) (j + 1)) v s G hG⟩
end Formalism.L2.G.Pend
