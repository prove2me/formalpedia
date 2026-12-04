-- Prove2me | solution 1 for Formalism.L2.G.Pend.sum_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:48:41.289133+00:00
-- url     : https://prove2.me/submissions/b185c11b-5f4a-42d3-9832-93524cb803d1

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_f9.hex_f7.Thm_Formalism_L2_G_Pend_kap_eq
import Theorems.hex_e0.hex_d1.Thm_Formalism_L2_G_Pend_sum_nuv
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq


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
theorem _root_.solution (j : ℕ) (hm : m₀ + 1 = NN X.G.P.m X.t j)
    (hlam : ∀ v s (i : Fin (m₀ + 1)), X.nuv v (j + 1) s (i.val + 1) = lam v s i + X.Fl.w v (j + 1) s)
    (v : X.Pl) (s : Fin (X.G.P.n' v)) (ho : IsOddPos s) :
    ((∑ t, nuOf (lamAt (lam v) s) t : ℕ) : ℤ) = (NN X.G.P.m X.t j : ℤ) * cMu X j v s - szMu X j v s := by
  push_cast
  rw [Finset.sum_congr rfl fun t _ => kap_eq X j m₀ lam hlam v s ho t, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show (∑ x : Fin (m₀ + 1), X.nuv v (j + 1) s (x.rev.val + 1)) = ∑ i : Fin (m₀ + 1), X.nuv v (j + 1) s (i.val + 1) from
      Equiv.sum_comp Fin.revPerm (fun i : Fin (m₀ + 1) => X.nuv v (j + 1) s (i.val + 1)),
    sum_nuv X j m₀ hm v s, hm]
end Formalism.L2.G.Pend
