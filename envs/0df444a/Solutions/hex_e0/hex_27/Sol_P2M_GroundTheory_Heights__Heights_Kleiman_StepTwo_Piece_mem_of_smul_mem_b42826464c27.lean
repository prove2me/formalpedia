-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_of_smul_mem_b42826464c27
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:50.369245+00:00
-- url     : https://prove2.me/submissions/6c2b8101-5163-431e-bd2b-a96129258cb2

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Theorems.hex_37.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_eq_of_mem_twistMod_c135641a69a8
import Theorems.hex_5f.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_mem_twist_e44e459fbc67
import Theorems.hex_ec.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mul_mem_twistMod_of_dual_316f15c01ee6
import Theorems.hex_2c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_mem_twist_idealSys_of_X_mem_a82bb23d577b
import Theorems.hex_88.hex_37.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_of_mem_tilde_5d260e101d30
import Theorems.hex_27.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_zpow_mul_smul_mem_tilde_a2fac4fab6c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E]
  (N₀ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} {pp : Ideal (Poly S N)} (Q : LineBundle S x) (c : ℤ)
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution (hpp : pp.IsPrime)
    (hiff : ∀ (f : Poly S N) (d : ℕ), f.IsHomogeneous d → (f ∈ pp ↔ aeval x f • g ∈ N₀.piece (e + d)))
    (I : Chart x) {q : Ω} (hq : q ∈ (Q.twist (twistSys S x (c - e))).sub I)
    (hqg : q • g ∈ ((N₀.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) :
    q ∈ ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)).sub I := by
  obtain ⟨i, hi⟩ := I.2.1
  have hxi : x i ≠ 0 := (mem_support x).mp (I.2.2 hi)
  by_cases hX : ∃ j ∈ I.1, (X j : Poly S N) ∈ pp
  · obtain ⟨j, hj, hXj⟩ := hX
    exact mem_twist_idealSys_of_X_mem _ I hj hXj hq
  push Not at hX
  have hmonos : ∀ t ∈ monos (S := S) I.1, t ∉ pp := by
    intro t ht
    induction ht using Submonoid.closure_induction with
    | mem a ha =>
      obtain ⟨j, hj, rfl⟩ := ha
      exact hX j hj
    | one => exact (Ideal.ne_top_iff_one pp).mp hpp.ne_top
    | mul a b _ _ ha hb =>
      intro hab
      rcases hpp.mem_or_mem hab with h | h
      exacts [ha h, hb h]
  obtain ⟨Q', hQ'⟩ := Q.invertible I
  have h1 : (1 : Ω) ∈ Q.sub I * Q' := by
    rw [hQ']
    exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have key : ∀ z ∈ Q.sub I * Q', z * q ∈ ((Q.twist (twistSys S x (c - e))).twist (idealSys x pp)).sub I := by
    intro z hz
    induction hz using Submodule.mul_induction_on' with
    | mem_mul_mem q₁ hq₁ q₂ hq₂ =>
      have hdual : ∀ a ∈ Q.sub I, q₂ * a ∈ chartRing S x I := by
        intro a ha
        have h2 : q₂ * a ∈ Q.sub I * Q' := by
          rw [mul_comm q₂ a]
          exact Submodule.mul_mem_mul ha hq₂
        rw [hQ'] at h2
        obtain ⟨b, hb⟩ := Submodule.mem_one.mp h2
        rw [← hb]
        exact b.2
      obtain ⟨β, hβ⟩ := exists_eq_of_mem_twistMod I hi (mul_mem_twistMod_of_dual _ I hdual hq)
      have hin := zpow_mul_smul_mem_tilde N₀ _ I hi hdual hqg
      have heq : x i ^ (-c) * q₂ * q = β * x i ^ (-e) := by
        rw [mul_assoc, hβ, mul_left_comm, ← zpow_add₀ hxi, show -c + (c - e) = -e by ring]
      have hβg : ((β : Ω) * x i ^ (-e)) • g ∈ N₀.tilde 0 I := by
        rw [← heq, mul_smul]
        exact hin
      have hβp : (β : Ω) ∈ idealMod (x := x) pp I := by
        obtain ⟨t, d', ht, htd, n, hn, hnt⟩ := exists_of_mem_tilde N₀ I hβg
        obtain ⟨h, s, d, hs, hh, hsd, hβs⟩ := β.2
        obtain ⟨k, l, hkl⟩ : ∃ k l : ℕ, e = k - l := ⟨e.toNat, (-e).toNat, by omega⟩
        have hs0 := eval_ne_zero_of_mem_monos I hs
        have ht0 := eval_ne_zero_of_mem_monos I ht
        have hz : x i ^ (-e) = x i ^ l / x i ^ k := by
          rw [hkl, neg_sub, zpow_sub₀ hxi, zpow_natCast, zpow_natCast]
        have heq2 : aeval x (h * t * X i ^ l) • g = aeval x (s * X i ^ k) • n := by
          calc aeval x (h * t * X i ^ l) • g
              = (aeval x s * aeval x t * x i ^ k) • (((β : Ω) * x i ^ (-e)) • g) := by
                rw [smul_smul, hβs, hz]
                congr 1
                simp only [map_mul, map_pow, aeval_X]
                field_simp
            _ = (aeval x s * aeval x t * x i ^ k) • ((aeval x t)⁻¹ • n) := by rw [hnt]
            _ = aeval x (s * X i ^ k) • n := by
                rw [smul_smul]
                congr 1
                simp only [map_mul, map_pow, aeval_X]
                field_simp
        have hmem : aeval x (h * t * X i ^ l) • g ∈ N₀.piece (e + ↑(d + d' + l)) := by
          have h2 := N₀.smul_mem (d + k) (d' + 0) (s * X i ^ k) n (hsd.mul (isHomogeneous_X_pow i k)) hn
          rw [heq2]
          convert h2 using 2
          push_cast
          omega
        have hp := (hiff _ _ ((hh.mul htd).mul (isHomogeneous_X_pow i l))).mpr hmem
        rcases hpp.mem_or_mem hp with h3 | h3
        · rcases hpp.mem_or_mem h3 with h4 | h4
          · rw [hβs]
            exact Submodule.subset_span ⟨h, s, d, h4, hs, hh, hsd, rfl⟩
          · exact absurd h4 (hmonos t ht)
        · exact absurd h3 (hmonos _ (pow_mem (X_mem_monos hi) l))
      refine Submodule.subset_span ⟨β, hβp, x i ^ (c - e) * q₁, zpow_mul_mem_twist Q.toSubSystem I hi _ hq₁, ?_⟩
      rw [smul_eq_mul, mul_assoc, hβ]
      ring
    | add a _ b _ ha hb =>
      rw [add_mul]
      exact add_mem ha hb
  simpa using key 1 h1
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
