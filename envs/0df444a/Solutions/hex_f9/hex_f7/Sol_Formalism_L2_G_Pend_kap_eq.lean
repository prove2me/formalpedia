-- Prove2me | solution 1 for Formalism.L2.G.Pend.kap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:43:54.361521+00:00
-- url     : https://prove2.me/submissions/2e5757c7-1955-45aa-b0c0-dba9da121a89

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_af.hex_f3.Thm_Formalism_L2_G_Pend_nuv_le_first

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
include hlam
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) (ho : IsOddPos s) (t : Fin (m₀ + 1)) :
    ((nuOf (lamAt (lam v) s) t : ℕ) : ℤ) = cMu X j v s - X.nuv v (j + 1) s (t.rev.val + 1) := by
  have hne : ¬ Even s.val := by
    rw [Nat.not_even_iff]
    exact ho
  have h1 : cMu X j v s = lam v s 0 + X.Fl.w v (j + 1) s := hlam v s 0
  have h2 := nuv_le_first X v j s (t.rev.val + 1)
  unfold nuOf lamAt
  rw [if_neg hne, Int.toNat_of_nonneg]
  · rw [h1, hlam, Fin.rev_last]
    ring
  · rw [Fin.rev_last]
    have : X.nuv v (j + 1) s 1 = cMu X j v s := rfl
    rw [this, h1, hlam] at h2
    linarith
end Formalism.L2.G.Pend
