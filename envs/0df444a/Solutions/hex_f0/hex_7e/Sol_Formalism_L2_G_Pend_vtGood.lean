-- Prove2me | solution 1 for Formalism.L2.G.Pend.vtGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:31:51.14053+00:00
-- url     : https://prove2.me/submissions/be608fdb-9933-4a0c-91ff-0cb020001803

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_63.hex_c9.Thm_Formalism_L2_G_Pend_vtG_good
import Theorems.hex_fe.hex_65.Thm_Formalism_L2_G_Pend_nuv_low
import Theorems.hex_ed.hex_70.Thm_Formalism_L2_G_Pend_nuv_high
import Theorems.hex_3a.hex_c6.Thm_Formalism_L2_G_Pend_subD_X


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
open MvPolynomial Formalism.GradedWeylDivisibility
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
variable (j m₀ : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
  (lam : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (m₀ + 1) → ℤ)
  (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
variable (φ : MvPolynomial (Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1))) X.G.Kf →ₐ[X.G.Kf] DA X Kc j)
  (hφ : ∀ v s a t, φ (MvPolynomial.X ⟨v, (s, (a, t))⟩) = ySub X Kc j v s (Fin.cast hm a) (Fin.cast hm t))
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (G : (X.Pj j).Xsp) (hG : G ∈ (X.Pj j).Vtup) :
    denD X Kc j ∣ subD X Kc j G * numD X Kc j := by
  cases j with
  | zero =>
    exact vtG_good X Kc 0 X.G.P.m (rankJ X 0) X.G.P.lam0 (fun v s i => nuv_low X 0 v s i.val i.isLt) (subD X Kc 0)
      (fun v s a t => subD_X X Kc 0 _) G hG
  | succ j =>
    refine vtG_good X Kc (j + 1) (X.G.P.m + (j + 1) * (X.Fl.t + 1)) (rankJ X (j + 1))
      (fun v s => liftWt X.Fl.t X.G.P.m (X.G.P.lam0 v s) (fun i => X.Fl.w v i s) (j + 1)) ?_ (subD X Kc (j + 1))
      (fun v s a t => subD_X X Kc (j + 1) _) G hG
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
end Formalism.L2.G.Pend
