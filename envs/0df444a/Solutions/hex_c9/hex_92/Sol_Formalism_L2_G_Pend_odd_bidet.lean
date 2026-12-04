-- Prove2me | solution 1 for Formalism.L2.G.Pend.odd_bidet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:03:03.764154+00:00
-- url     : https://prove2.me/submissions/e7cd2539-ac42-41a8-8b39-e56eb095131d

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
import Theorems.hex_25.hex_58.Thm_Formalism_L2_G_Pend_col_id
import Theorems.hex_88.hex_84.Thm_Formalism_L2_G_Pend_cancel_exp
import Theorems.hex_0a.hex_ac.Thm_Formalism_L2_G_Pend_YtMat_eq
import Theorems.hex_e2.hex_80.Thm_Formalism_L2_G_Pend_initMinor_cat
import Theorems.hex_95.hex_6d.Thm_Formalism_L2_G_Pend_cols_idS
import Theorems.hex_6f.hex_ac.Thm_Formalism_L2_G_Pend_catM_full
import Theorems.hex_c2.hex_66.Thm_Formalism_L2_G_Pend_det_YtMat_ne_zero
import Theorems.hex_d8.hex_29.Thm_Formalism_L2_G_Pend_det_yMat_ne_zero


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
theorem _root_.solution (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) (K : ℕ) (sz : Fin K → ℕ)
    (hsz : ∀ k, sz k ≤ NN X.G.P.m X.t j) (I : ∀ k, Fin (sz k) → Fin (NN X.G.P.m X.t j))
    (h1 : ((∑ k, sz k : ℕ) : ℤ) = (NN X.G.P.m X.t j : ℤ) * cMu X j v s - szMu X j v s)
    (h2 : (((Finset.univ.filter fun k => 0 < sz k).card : ℕ) : ℤ) ≤ cMu X j v s) :
    (yMat X Kc j v s).det ^ (-exY X j v s).toNat * (YtMat X Kc j v s).det ^ (-exT X j v s).toNat ∣
      (∏ k, (Matrix.of fun p q : Fin (sz k) => (YtMat X Kc j v s).adjugate (I k p) (Fin.castLE (hsz k) q)).det) *
        ((yMat X Kc j v s).det ^ (exY X j v s).toNat * (YtMat X Kc j v s).det ^ (exT X j v s).toNat) := by
  classical
  have hNN : (NN X.G.P.m X.t j) ≤ (NN X.G.P.m X.t (j + 1)) := NN_le X j
  have hN1 : 1 ≤ (NN X.G.P.m X.t (j + 1)) := by unfold NN; omega
  choose u x hux using fun k => initMinor_cat (R := DA X Kc j) (hsz k) (I k)
  set T := Finset.univ.filter fun k : Fin K => 0 < sz k with hT
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = cMu X j v s - (T.card : ℤ) := ⟨(cMu X j v s - T.card).toNat, by omega⟩
  have hprod : (∏ k, (Matrix.of fun p q : Fin (sz k) =>
      (YtMat X Kc j v s).adjugate (I k p) (Fin.castLE (hsz k) q)).det) =
      (∏ k ∈ T, u k) * ∏ k ∈ T, (catM ((NN X.G.P.m X.t j) - sz k) (YtMat X Kc j v s).adjugate (x k)).det := by
    rw [← Finset.prod_mul_distrib, hT, Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs with hk
    · exact hux k _
    · have h0 : sz k = 0 := by omega
      have : IsEmpty (Fin (sz k)) := by rw [h0]; infer_instance
      exact Matrix.det_isEmpty
  have key := cols_idS hNN (yMat X Kc j v s) (dMat X Kc j v s) (shiftI X j) (fun _ => rfl) T x (fun k => (NN X.G.P.m X.t j) - sz k)
    (fun k => Nat.sub_le _ _)
  have full := col_id hNN (yMat X Kc j v s) (dMat X Kc j v s) (shiftI X j) (fun _ => rfl)
    (fun a i => if a.val = i then (1 : DA X Kc j) else 0) (NN X.G.P.m X.t j) le_rfl
  rw [← YtMat_eq] at key full
  rw [catM_full, Matrix.det_one, mul_one, Nat.sub_self, pow_zero, one_mul] at full
  set ε := (YtMat X Kc j v s).det with hε
  set δ := (yMat X Kc j v s).det with hδ
  set Qf := (catM (NN X.G.P.m X.t j) (yMat X Kc j v s) (mulC (dMat X Kc j v s).transpose
    fun a i => if a.val = i then (1 : DA X Kc j) else 0)).det with hQf
  set P := ∏ k ∈ T, (catM ((NN X.G.P.m X.t j) - sz k) (YtMat X Kc j v s).adjugate (x k)).det with hP
  set Q := ∏ k ∈ T, (catM ((NN X.G.P.m X.t j) - sz k) (yMat X Kc j v s) (mulC (dMat X Kc j v s).transpose (x k))).det with hQ
  have comb : ε ^ (T.card + r) * δ ^ ((∑ k ∈ T, ((NN X.G.P.m X.t (j + 1)) - ((NN X.G.P.m X.t j) - sz k))) + r * ((NN X.G.P.m X.t (j + 1)) - (NN X.G.P.m X.t j))) * P =
      ε ^ (∑ k ∈ T, ((NN X.G.P.m X.t j) - ((NN X.G.P.m X.t j) - sz k))) * δ ^ (T.card * ((NN X.G.P.m X.t (j + 1)) - 1) + r * ((NN X.G.P.m X.t (j + 1)) - 1)) * (Q * Qf ^ r) := by
    have fr : (ε * δ ^ ((NN X.G.P.m X.t (j + 1)) - (NN X.G.P.m X.t j))) ^ r = (δ ^ ((NN X.G.P.m X.t (j + 1)) - 1) * Qf) ^ r := by rw [full]
    calc _ = (ε ^ T.card * δ ^ (∑ k ∈ T, ((NN X.G.P.m X.t (j + 1)) - ((NN X.G.P.m X.t j) - sz k))) * P) * (ε * δ ^ ((NN X.G.P.m X.t (j + 1)) - (NN X.G.P.m X.t j))) ^ r := by
          rw [pow_add, pow_add, mul_pow, ← pow_mul, mul_comm ((NN X.G.P.m X.t (j + 1)) - (NN X.G.P.m X.t j)) r]; ring
      _ = _ := by rw [key, fr, pow_add, mul_pow, ← pow_mul, mul_comm ((NN X.G.P.m X.t (j + 1)) - 1) r]; ring
  have sT : (∑ k ∈ T, sz k) = ∑ k, sz k := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rfl
    · omega
  have c1 : ((∑ k ∈ T, ((NN X.G.P.m X.t j) - ((NN X.G.P.m X.t j) - sz k)) : ℕ) : ℤ) = ((NN X.G.P.m X.t j) : ℤ) * cMu X j v s - szMu X j v s := by
    rw [← h1, ← sT]
    congr 1
    exact Finset.sum_congr rfl fun k _ => Nat.sub_sub_self (hsz k)
  have c2 : ((∑ k ∈ T, ((NN X.G.P.m X.t (j + 1)) - ((NN X.G.P.m X.t j) - sz k)) : ℕ) : ℤ) =
      (T.card : ℤ) * (((NN X.G.P.m X.t (j + 1)) : ℤ) - (NN X.G.P.m X.t j)) + (((NN X.G.P.m X.t j) : ℤ) * cMu X j v s - szMu X j v s) := by
    rw [← h1, ← sT]
    push_cast
    rw [Finset.sum_congr rfl fun k _ => show ((((NN X.G.P.m X.t (j + 1)) - ((NN X.G.P.m X.t j) - sz k) : ℕ)) : ℤ) = (((NN X.G.P.m X.t (j + 1)) : ℤ) - (NN X.G.P.m X.t j)) + sz k by
      have := hsz k; omega]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have fin := cancel_exp (det_YtMat_ne_zero X Kc j v s) (det_yMat_ne_zero X Kc j v s) comb (exY X j v s) (exT X j v s)
    (by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, c2, Nat.cast_sub hNN, Nat.cast_sub hN1, hr]
      unfold exY
      push_cast
      ring)
    (by
      rw [Nat.cast_add, c1, hr]
      unfold exT
      ring)
  rw [hprod]
  exact ⟨(∏ k ∈ T, u k) * (Q * Qf ^ r), by rw [mul_assoc, fin]; ring⟩
end Formalism.L2.G.Pend
