-- Prove2me | solution 1 for GlobalTheory.ClassFin.SiegelBound.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:02:31.231832+00:00
-- url     : https://prove2.me/submissions/fa2a6341-b3ff-4891-9bb0-b1f444340a2e

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MatrixKroneckerPowerTensorActionAlgebra
import Definitions.hex_f8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BorelHarishChandra
import Theorems.hex_b6.hex_23.Thm_GlobalTheory_ClassFin_SiegelBound_Bdd_mul
import Theorems.hex_ec.hex_a5.Thm_GlobalTheory_ClassFin_SiegelBound_Bdd_adj
import Theorems.hex_53.hex_c8.Thm_GlobalTheory_ClassFin_SiegelBound_Bdd_ct
import Theorems.hex_c2.hex_02.Thm_GlobalTheory_ClassFin_SiegelBound_bdd_unitary
import Theorems.hex_2d.hex_79.Thm_GlobalTheory_ClassFin_SiegelBound_Bdd_nsq_act
import Theorems.hex_55.hex_f1.Thm_GlobalTheory_ClassFin_SiegelBound_sq_le_nsq
import Theorems.hex_3a.hex_fb.Thm_GlobalTheory_ClassFin_tpow_act_algebra


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.SiegelBound
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : Type}
namespace GlobalTheory.ClassFin.SiegelBound
theorem _root_.solution {m : ℕ} (d : Fin m → ℕ) (v : TIdx ι d → ℂ)
    (h1 : ∀ C : ℝ, ∃ C' : ℝ, ∀ y : Matrix ι ι ℂ, y.det = 1 → nsq (act d v y) ≤ C →
      ∃ h : Matrix ι ι ℂ, h.det = 1 ∧ act d v h = v ∧ ∀ i j, ‖(h * y) i j‖ ≤ C')
    (h2 : ∀ g : Matrix ι ι ℂ, g.det = 1 → act d v g = v → act d v gᴴ = v)
    (c : ℝ) (hc : 0 < c) (K N D : T → Matrix ι ι ℂ) (e : T → ι → ℂ)
    (hK : ∀ t, (K t)ᴴ * K t = 1) (hKd : ∀ t, (K t).det = 1) (hNd : ∀ t, (N t).det = 1)
    (hDd : ∀ t, (D t).det = 1) (hDh : ∀ t, (D t)ᴴ = D t) (hDe : ∀ t, D t * diagonal (e t) = 1)
    (hN : Bdd N) (hN1 : Bdd fun t => D t * N t * diagonal (e t))
    (hN2 : Bdd fun t => D t * (D t * N t * diagonal (e t)) * diagonal (e t))
    (hw : ∀ t j, act d v (K t * D t * N t) j = 0 ∨ c ≤ ‖act d v (K t * D t * N t) j‖) :
    ∃ C' : ℝ, ∀ t, nsq (act d v (K t * D t * N t)) ≤ C' := by
  have amul : ∀ (u : TIdx ι d → ℂ) (y z : Matrix ι ι ℂ), act d u (y * z) = act d (act d u y) z :=
    fun u => ((GlobalTheory.ClassFin.tpow_act_algebra ι ℂ).2 m d u).2.1
  have adiag : ∀ (u : TIdx ι d → ℂ) (a : ι → ℂ) (k : TIdx ι d),
      act d u (diagonal a) k = u k * ∏ j, a (k.2 j) := fun u => ((GlobalTheory.ClassFin.tpow_act_algebra ι ℂ).2 m d u).2.2.1
  have aone : act d v 1 = v := ((GlobalTheory.ClassFin.tpow_act_algebra ι ℂ).2 m d v).1
  have heD : ∀ t, diagonal (e t) * D t = 1 := fun t => mul_eq_one_comm.1 (hDe t)
  have hKK : ∀ t, K t * (K t)ᴴ = 1 := fun t => mul_eq_one_comm.1 (hK t)
  have hed : ∀ t, (diagonal (e t)).det = 1 := fun t => by
    have := congrArg Matrix.det (hDe t)
    rwa [det_mul, hDd, one_mul, det_one] at this
  obtain ⟨C₁, hC₁⟩ := ((bdd_unitary hK).mul hN1).nsq_act d v
  have hz : ∀ t, nsq (act d v (K t * D t * N t * diagonal (e t) * diagonal (e t))) ≤
      ∑ _j : TIdx ι d, (C₁ / c) ^ 2 := by
    intro t
    refine Finset.sum_le_sum fun j _ => ?_
    have h3 := (sq_le_nsq _ j).trans (hC₁ t)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, amul, adiag] at h3
    rw [amul, adiag, amul, adiag]
    rcases hw t j with h0 | h0
    · rw [h0]; simp; positivity
    · rw [norm_mul] at h3
      rw [norm_mul, norm_mul]
      set W := ‖act d v (K t * D t * N t) j‖
      set X := ‖∏ l, e t (j.2 l)‖
      have hX : 0 ≤ X := norm_nonneg _
      have hW : 0 ≤ W := norm_nonneg _
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [le_div_iff₀ hc]
      calc W * X * X * c ≤ W * X * X * W := by gcongr
        _ = (W * X) ^ 2 := by ring
        _ ≤ C₁ := h3
  obtain ⟨C₂, hC₂⟩ := h1 (∑ _j : TIdx ι d, (C₁ / c) ^ 2)
  have hex := fun t => hC₂ _ (by simp only [det_mul, hKd, hDd, hNd, hed, mul_one]) (hz t)
  choose h hd hv hb using hex
  have hb' : Bdd fun t => h t * (K t * D t * N t * diagonal (e t) * diagonal (e t)) := ⟨C₂, hb⟩
  have hω := hb'.mul hN2.adj
  have eω : ∀ t, h t * (K t * D t * N t * diagonal (e t) * diagonal (e t)) *
      (D t * (D t * N t * diagonal (e t)) * diagonal (e t)).adjugate = h t * K t * diagonal (e t) := by
    intro t
    have e1 : K t * D t * N t * diagonal (e t) * diagonal (e t) =
        K t * diagonal (e t) * (D t * (D t * N t * diagonal (e t)) * diagonal (e t)) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal (e t)) (D t), heD, Matrix.one_mul]
    rw [e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (adjugate _), mul_adjugate]
    simp only [det_mul, hDd, hNd, hed, mul_one, one_smul, Matrix.mul_assoc]
  simp only [eω] at hω
  have hh : ∀ t, h t * (h t).adjugate = 1 := fun t => by rw [mul_adjugate, hd, one_smul]
  have eadj : ∀ t, (h t * K t * diagonal (e t)).adjugate = D t * (K t)ᴴ * (h t).adjugate := by
    intro t
    have l : (h t * K t * diagonal (e t)).adjugate * (h t * K t * diagonal (e t)) = 1 := by
      rw [adjugate_mul]; simp only [det_mul, hd, hKd, hed, mul_one, one_smul]
    have r : (h t * K t * diagonal (e t)) * (D t * (K t)ᴴ * (h t).adjugate) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (diagonal (e t)) (D t), heD, Matrix.one_mul, ← Matrix.mul_assoc (K t), hKK,
        Matrix.one_mul, hh]
    exact left_inv_eq_right_inv l r
  obtain ⟨C₃, hC₃⟩ := (hω.adj.ct.mul hN).nsq_act d v
  refine ⟨C₃, fun t => ?_⟩
  have hfix : act d v ((h t).adjugate)ᴴ = v := by
    refine h2 _ (by rw [det_adjugate, hd, one_pow]) ?_
    conv_lhs => rw [← hv t]
    rw [← amul, hh, aone]
  have := hC₃ t
  rw [eadj, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hDh, Matrix.mul_assoc,
    amul, hfix] at this
  exact this
end GlobalTheory.ClassFin.SiegelBound
