-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.exists_dualFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:44.961387+00:00
-- url     : https://prove2.me/submissions/c9da3966-1439-4b50-be1d-9136d7d0baaa

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_35.hex_19.Thm_DualFramesAlt_FrameAbs_MatIn_neg
import Theorems.hex_93.hex_28.Thm_DualFramesAlt_FrameAbs_MatIn_mul_left
import Theorems.hex_0a.hex_ea.Thm_DualFramesAlt_FrameAbs_MatIn_transpose
import Theorems.hex_f0.hex_c3.Thm_DualFramesAlt_FrameAbs_frame_exists_of_eigenvalues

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
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A}
    {Γ : Matrix (Fin d) (Fin d) A} {π : A} {ev : ℕ → A} (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) :
    ∃ F, IsDualFrame σ Γ π (∏ y ∈ Finset.Ico 1 M, ev y) M F := by
  have hinv : Γ⁻¹ * Γ = 1 := Matrix.nonsing_inv_mul Γ h.hΓunit
  have hΓ' : MatIn (Ideal.span {π}) ((Γ⁻¹)ᵀ - 1) := by
    have e : (Γ⁻¹)ᵀ - 1 = (Γ⁻¹ * (-(Γ - 1)))ᵀ := by
      rw [Matrix.mul_neg, Matrix.mul_sub, hinv, Matrix.mul_one, neg_sub, Matrix.transpose_sub,
        Matrix.transpose_one]
    rw [e]
    exact (MatIn.mul_left h.hΓ.neg).transpose
  obtain ⟨H', h1, h2⟩ := frame_exists_of_eigenvalues h.hσ hΓ' h.hσπ h.hσev M hM
  refine ⟨H'ᵀ, ?_, ?_⟩
  · have := h1.transpose
    rwa [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] at this
  · have hΓΓ : Γᵀ * (Γ⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    have key : (H'ᵀ * Γ - H'ᵀ.map σ)ᵀ = -(Γᵀ * ((Γ⁻¹)ᵀ * H'.map σ - H')) := by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_map, Matrix.transpose_transpose, Matrix.mul_sub, ← Matrix.mul_assoc, hΓΓ,
        Matrix.one_mul, neg_sub]
    have := ((MatIn.mul_left (X := Γᵀ) h2).neg).transpose
    rwa [← key, Matrix.transpose_transpose] at this
end DualFramesAlt.FrameAbs
