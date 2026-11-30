-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JDBeta.claimA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:03:36.534124+00:00
-- url     : https://prove2.me/submissions/ca01d460-45ac-4dfb-89f5-afa8744e6387

import Definitions.hex_02.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPRad
import Definitions.hex_82.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpPBeta
import Theorems.hex_e3.hex_1f.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_Pt_apply
import Theorems.hex_bc.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_rowsR_val
import Theorems.hex_4a.hex_50.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_rowsR_strictMono
import Theorems.hex_81.hex_ec.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_colR_lt
import Theorems.hex_15.hex_31.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_colR_eq
import Theorems.hex_23.hex_3f.Thm_Formalism_FourierDecayAlt_P_CutMP_JDBeta_colR_gt
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JDBeta
open Formalism.FourierDecayAlt.P.CutMP Matrix
noncomputable section
variable {k r : ℕ}
variable (z : Fin (2 * r + k + 1) → ℂ) (x : Q.Mx k r) (v : Fin r → ℂ)
  (h1 : ∀ a : Fin r, ginvH k r x *ᵥ bvec (eI k r a) = v a • bvec (esI k r a))
  (h2 : ∀ p : Fin (2 * r + k + 1), p.val < r → (ginvH k r x *ᵥ z) p = 0)
include h1
include h2
namespace Formalism.FourierDecayAlt.P.CutMP.JDBeta
theorem _root_.solution (J : Fin (r + k) → Fin (2 * r + k + 1)) (hJ : StrictMono J) (σ : Equiv.Perm (Fin (2 * r + k + 1)))
    (hσ : ∏ i, colR k r z x J i (σ i) ≠ 0) : ∃ t, J = rowsR k r t ∧ σ = Pt k r t := by
  classical
  have hne : ∀ i, colR k r z x J i (σ i) ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hσ i (Finset.mem_univ _)
  have hlt : ∀ q : Fin (2 * r + k + 1), q.val < r → (σ q).val = r + k + 1 + q.val := by
    intro q hq
    have := hne q
    rw [colR_lt z x v h1 J q _ hq] at this
    by_contra h
    exact this (if_neg h)
  have hgt : ∀ (q : Fin (2 * r + k + 1)) (hq : r < q.val), σ q = J ⟨q.val - r - 1, by have := q.isLt; omega⟩ := by
    intro q hq
    have := hne q
    rw [colR_gt z x J q _ hq] at this
    by_contra h
    exact this (if_neg h)
  have hr0 : r ≤ (σ ⟨r, by omega⟩).val := by
    by_contra h
    have := hne ⟨r, by omega⟩
    rw [colR_eq z x J _ _ rfl, h2 _ (by omega)] at this
    exact this rfl
  have hstar : ∀ (p : Fin (2 * r + k + 1)) (q : Fin (2 * r + k + 1)), r < q.val → r + k < (σ q).val → False := by
    intro p q hq hs
    have hq' : (σ q).val - r - k - 1 < r := by have := (σ q).isLt; omega
    have e := hlt ⟨(σ q).val - r - k - 1, by omega⟩ hq'
    have : σ ⟨(σ q).val - r - k - 1, by omega⟩ = σ q := Fin.ext (by simp only at e; omega)
    have := congrArg Fin.val (σ.injective this)
    simp only at this
    omega
  have hr1 : (σ ⟨r, by omega⟩).val ≤ r + k := by
    by_contra h
    have hq' : (σ ⟨r, by omega⟩).val - r - k - 1 < r := by have := (σ ⟨r, by omega⟩).isLt; omega
    have e := hlt ⟨(σ ⟨r, by omega⟩).val - r - k - 1, by omega⟩ hq'
    have : σ ⟨(σ ⟨r, by omega⟩).val - r - k - 1, by omega⟩ = σ ⟨r, by omega⟩ := Fin.ext (by simp only at e; omega)
    have := congrArg Fin.val (σ.injective this)
    simp only at this
    omega
  set t : Fin (k + 1) := ⟨(σ ⟨r, by omega⟩).val - r, by omega⟩ with ht
  have hJS : ∀ j : Fin (r + k), (J j).val ≤ r + k ∧ (J j).val ≠ r + t.val := by
    intro j
    have e := hgt ⟨r + 1 + j.val, by have := j.isLt; omega⟩ (by simp only; omega)
    have ej : (⟨(r + 1 + j.val) - r - 1, by have := j.isLt; omega⟩ : Fin (r + k)) = j := Fin.ext (by simp only; omega)
    rw [ej] at e
    rw [← e]
    constructor
    · by_contra h
      exact hstar 0 ⟨r + 1 + j.val, by have := j.isLt; omega⟩ (by show r < r + 1 + j.val; omega) (by omega)
    · intro h
      have : σ ⟨r + 1 + j.val, by have := j.isLt; omega⟩ = σ ⟨r, by omega⟩ := Fin.ext (by rw [h, ht]; simp only; omega)
      have := congrArg Fin.val (σ.injective this)
      simp only at this
      omega
  let S : Finset (Fin (2 * r + k + 1)) := Finset.univ.filter fun p => p.val ≤ r + k ∧ p.val ≠ r + t.val
  have hSimg : S = Finset.univ.image (rowsR k r t) := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1', h2'⟩
      refine ⟨⟨if p.val < r + t.val then p.val else p.val - 1, by have := t.isLt; split_ifs <;> omega⟩, ?_⟩
      apply Fin.ext
      rw [rowsR_val]
      simp only
      split_ifs <;> omega
    · rintro ⟨j, rfl⟩
      rw [rowsR_val]
      have := j.isLt
      split_ifs <;> omega
  have hcard : S.card = r + k := by
    rw [hSimg, Finset.card_image_of_injective _ (rowsR_strictMono t).injective, Finset.card_univ, Fintype.card_fin]
  have hJeq : J = rowsR k r t := by
    have e1 := Finset.orderEmbOfFin_unique hcard (f := J) (fun j => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hJS j) hJ
    have e2 := Finset.orderEmbOfFin_unique hcard (f := rowsR k r t) (fun j => by
      rw [hSimg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) (rowsR_strictMono t)
    rw [e1, e2]
  refine ⟨t, hJeq, ?_⟩
  ext q
  rw [Pt_apply]
  simp only [ptv]
  rcases lt_trichotomy q.val r with hq | hq | hq
  · rw [hlt q hq, if_pos hq]
  · have htv : t.val = (σ ⟨r, by omega⟩).val - r := by rw [ht]
    have e : q = ⟨r, by omega⟩ := Fin.ext hq
    rw [if_neg (by omega), if_pos hq, e]
    omega
  · rw [hgt q hq, hJeq, rowsR_val]
    simp only [Fin.val_mk]
    split_ifs <;> omega
end Formalism.FourierDecayAlt.P.CutMP.JDBeta
