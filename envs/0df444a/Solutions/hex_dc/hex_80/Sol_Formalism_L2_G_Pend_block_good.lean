-- Prove2me | solution 1 for Formalism.L2.G.Pend.block_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:22:08.678154+00:00
-- url     : https://prove2.me/submissions/6b7c36d7-bee3-4dd0-988d-3b8ccfa3f98e

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_87.hex_1d.Thm_Formalism_L2_G_Pend_nuv_nonneg
import Theorems.hex_c9.hex_92.Thm_Formalism_L2_G_Pend_odd_bidet
import Theorems.hex_e7.hex_79.Thm_Formalism_L2_G_Pend_sum_shapeDeg
import Theorems.hex_f9.hex_f7.Thm_Formalism_L2_G_Pend_kap_eq
import Theorems.hex_e0.hex_d1.Thm_Formalism_L2_G_Pend_sum_nuv
import Theorems.hex_c2.hex_d8.Thm_P2M_Formalism_L2_G_Pend_dvd_smul__b239d05baf6d
import Theorems.hex_b7.hex_92.Thm_Formalism_BasicNotions_RowSide_RowLatticeBoundForBasis_kap_eq
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain
import Theorems.hex_84.hex_ba.Thm_Formalism_L2_G_Pend_ySub_odd
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
include hm hlam hφ
namespace Formalism.L2.G.Pend
theorem _root_.solution (v : X.Pl) (s : Fin (X.G.P.n' v)) (F : MvPolynomial (Fin (m₀ + 1) × Fin (m₀ + 1)) X.G.Kf)
    (hF : F ∈ dualWeyl X.G.Kf (m₀ + 1) (m₀ + 1) (nuOf (lamAt (lam v) s))) :
    denB X Kc j v s ∣ φ (rename (fun x => (⟨v, (s, x)⟩ :
      Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1)))) F) * numB X Kc j v s := by
  by_cases ho : IsOddPos s
  swap
  · unfold denB
    rw [if_neg ho]
    exact one_dvd _
  rw [standardMonomialSpanDomain X.G.Kf (m₀ + 1) (m₀ + 1) (nuOf (lamAt (lam v) s))] at hF
  induction hF using Submodule.span_induction with
  | zero => rw [map_zero, map_zero, zero_mul]; exact dvd_zero _
  | add a b _ _ ha hb => rw [map_add, map_add, add_mul]; exact dvd_add ha hb
  | smul c a _ ha => rw [map_smul, map_smul, smul_mul_assoc]; exact dvd_smul' X c ha
  | mem F hF =>
    obtain ⟨K, sz, hsz, I, hshape, rfl⟩ := hF
    unfold denB numB
    rw [if_pos ho, if_pos ho]
    have hsz' : ∀ k, sz k ≤ NN X.G.P.m X.t j := fun k => hm ▸ hsz k
    have himg : φ (rename (fun x => (⟨v, (s, x)⟩ :
        Σ v : X.Pl, Fin (X.G.P.n' v) × (Fin (m₀ + 1) × Fin (m₀ + 1)))) (bideterminant X.G.Kf sz hsz I)) =
        ∏ k, (Matrix.of fun p q : Fin (sz k) =>
          (YtMat X Kc j v s).adjugate (Fin.cast hm (I k p)) (Fin.castLE (hsz' k) q)).det := by
      unfold bideterminant initMinor
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [AlgHom.map_det, AlgHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      show φ (rename _ (MvPolynomial.X (I k a, Fin.castLE (hsz k) b))) = _
      rw [rename_X, hφ, ySub_odd X Kc j v s ho]
      rfl
    rw [himg]
    refine odd_bidet X Kc j v s K sz hsz' (fun k p => Fin.cast hm (I k p)) ?_ ?_
    · rw [← sum_shapeDeg sz hsz, hshape]
      push_cast
      rw [Finset.sum_congr rfl fun t _ => kap_eq X j m₀ lam hlam v s ho t, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (∑ x : Fin (m₀ + 1), X.nuv v (j + 1) s (x.rev.val + 1)) = ∑ i : Fin (m₀ + 1), X.nuv v (j + 1) s (i.val + 1) from
          Equiv.sum_comp Fin.revPerm (fun i : Fin (m₀ + 1) => X.nuv v (j + 1) s (i.val + 1)),
        sum_nuv X j m₀ hm v s, hm]
    · have h0 : (Finset.univ.filter fun k => 0 < sz k).card = nuOf (lamAt (lam v) s) 0 := by
        rw [← hshape]
        rfl
      rw [h0, kap_eq X j m₀ lam hlam v s ho 0]
      have := nuv_nonneg X v j s ((0 : Fin (m₀ + 1)).rev.val + 1)
      linarith
end Formalism.L2.G.Pend
