-- Prove2me | solution 1 for Formalism.L2.G.Pend.polDel_hv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:40:01.239737+00:00
-- url     : https://prove2.me/submissions/32377c3a-d71a-4a24-a4d2-983a4ae2b7ee

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_98.hex_57.Thm_Formalism_L2_G_Pend_map_catM
import Theorems.hex_5c.hex_16.Thm_Formalism_L2_G_Pend_odd_block
import Theorems.hex_d0.hex_fc.Thm_Formalism_L2_G_Pend_polDel_prod
import Theorems.hex_9b.hex_58.Thm_Formalism_L2_G_Pend_subD_yL
import Theorems.hex_84.hex_ba.Thm_Formalism_L2_G_Pend_ySub_odd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
namespace Formalism.L2.G.Pend
section Hv
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
theorem subD_hvOdd (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (hs : IsOddPos s)
    (x : Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf) (c : ℕ) (h : Fin c → ℕ) :
    subD X Kc j (hvOdd X j v s x c h) =
      ∏ k, (catM (h k) (YtMat X Kc j v s).adjugate fun a i => algebraMap X.G.Kf (DA X Kc j) (x a i)).det := by
  unfold hvOdd
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [AlgHom.map_det]
  congr 1
  have := map_catM (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)
  rw [show (subD X Kc j).mapMatrix (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)) =
    (catM (h k) (yL X j v s) fun a i => MvPolynomial.C (x a i)).map (subD X Kc j : (X.Pj j).Xsp →+* DA X Kc j) from rfl,
    this]
  congr 1
  · exact (subD_yL X Kc j v s).trans (ySub_odd X Kc j v s hs)
  · funext a i
    exact (subD X Kc j).commutes (x a i)
end Hv
end Formalism.L2.G.Pend
end
end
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
theorem solution (j : ℕ) (x : ∀ v : X.Pl, Fin (X.G.P.n' v) → Fin (NN X.G.P.m X.t j) → ℕ → X.G.Kf)
    (c : ∀ v : X.Pl, Fin (X.G.P.n' v) → ℕ) (h : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)), Fin (c v s) → ℕ)
    (Ge : ∀ v : X.Pl, Fin (X.G.P.n' v) → (X.Pj j).Xsp)
    (hh : ∀ v s, IsOddPos s → ∀ k, h v s k ≤ NN X.G.P.m X.t j)
    (hc : ∀ v s, IsOddPos s → (c v s : ℤ) = cMu X j v s)
    (hs : ∀ v s, IsOddPos s → ((∑ k, h v s k : ℕ) : ℤ) = szMu X j v s) :
    polDel X Kc j (∏ v, ∏ s, if IsOddPos s then hvOdd X j v s (x v s) (c v s) (h v s) else Ge v s) =
      ∏ v, ∏ s, if IsOddPos s then hvOdd' X Kc j v s (x v s) (c v s) (h v s)
        else subD X Kc j (Ge v s) * (dyMat X Kc j v s).det ^ (X.nuv v (j + 1) s (NN X.G.P.m X.t j)).toNat := by
  apply polDel_prod
  intro v s
  unfold numB denB
  by_cases ho : IsOddPos s
  · rw [if_pos ho, if_pos ho, if_pos ho, if_pos ho, subD_hvOdd X Kc j v s ho]
    exact odd_block X Kc j v s _ (c v s) (h v s) (hh v s ho) (hc v s ho) (hs v s ho)
  · rw [if_neg ho, if_neg ho, if_neg ho, if_neg ho, one_mul]
