-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.frame_exists_of_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:34:52.403653+00:00
-- url     : https://prove2.me/submissions/d8e7edb2-03ca-4eb1-b7ad-96cd02833c2a

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_b5.hex_5b.Thm_DualFramesAlt_FrameAbs_MatIn_zero
import Theorems.hex_fc.hex_8c.Thm_DualFramesAlt_FrameAbs_MatIn_sub
import Theorems.hex_60.hex_d9.Thm_DualFramesAlt_FrameAbs_MatIn_smul
import Theorems.hex_3e.hex_31.Thm_DualFramesAlt_FrameAbs_MatIn_mono
import Theorems.hex_f9.hex_85.Thm_DualFramesAlt_FrameAbs_MatIn_exists_smul
import Theorems.hex_77.hex_39.Thm_DualFramesAlt_FrameAbs_MatIn_smul_self
import Theorems.hex_e0.hex_68.Thm_DualFramesAlt_FrameAbs_span_pow_le
import Theorems.hex_c6.hex_a0.Thm_DualFramesAlt_FrameAbs_map_smul_ring
import Theorems.hex_90.hex_33.Thm_DualFramesAlt_FrameAbs_map_sub_ring
import Theorems.hex_ff.hex_9b.Thm_DualFramesAlt_FrameAbs_mat_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {σ : A →+* A} {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution {Γ : Matrix (Fin d) (Fin d) A}
    (hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A))
    (hΓ : MatIn (Ideal.span {π}) (Γ - 1))
    (hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A))
    (hσev : ∀ y : ℕ, σ (ev y) = ev y) (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : Matrix (Fin d) (Fin d) A,
      MatIn (Ideal.span {π}) (H - (∏ y ∈ Finset.Ico 1 n, ev y) • (1 : Matrix (Fin d) (Fin d) A)) ∧
      MatIn (Ideal.span {π ^ n}) (Γ * H.map σ - H) := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨1, ?_, ?_⟩
    · rw [Finset.Ico_self, Finset.prod_empty, one_smul, sub_self]
      exact MatIn.zero
    · rw [Matrix.map_one σ (map_zero σ) (map_one σ), Matrix.mul_one, pow_one]
      exact hΓ
  | succ n hn ih =>
    obtain ⟨H, h1, h2⟩ := ih
    obtain ⟨W, hW⟩ := h2.exists_smul
    obtain ⟨R, hR⟩ := mat_core hσ hΓ hσπ n W
    refine ⟨ev n • H - π ^ n • W, ?_, ?_⟩
    · rw [Finset.prod_Ico_succ_top hn]
      have e : ev n • H - π ^ n • W - ((∏ y ∈ Finset.Ico 1 n, ev y) * ev n) •
          (1 : Matrix (Fin d) (Fin d) A) =
          ev n • (H - (∏ y ∈ Finset.Ico 1 n, ev y) • (1 : Matrix (Fin d) (Fin d) A)) - π ^ n • W := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e]
      exact (h1.smul _).sub ((MatIn.smul_self _ W).mono (span_pow_le π hn))
    · have hX : Γ * H.map σ = H + π ^ n • W := by rw [← hW]; abel
      have hY : Γ * (π ^ n • W).map σ = π ^ n • W + π ^ n • (ev n • W + π • R) := by
        rw [← hR]; abel
      have e : Γ * (ev n • H - π ^ n • W).map σ - (ev n • H - π ^ n • W) = π ^ (n + 1) • (-R) := by
        rw [map_sub_ring, map_smul_ring, hσev, Matrix.mul_sub, Matrix.mul_smul, hX, hY]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        ring
      rw [e]
      exact MatIn.smul_self _ _
end DualFramesAlt.FrameAbs
