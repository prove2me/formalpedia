-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.mat_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:44:35.017808+00:00
-- url     : https://prove2.me/submissions/55c5af75-2c5a-4039-9abf-0b932665453d

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_27.hex_38.Thm_DualFramesAlt_FrameAbs_MatIn_add
import Theorems.hex_fe.hex_61.Thm_DualFramesAlt_FrameAbs_MatIn_mul_right
import Theorems.hex_f9.hex_85.Thm_DualFramesAlt_FrameAbs_MatIn_exists_smul
import Theorems.hex_c6.hex_a0.Thm_DualFramesAlt_FrameAbs_map_smul_ring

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
theorem _root_.solution {Γ : Matrix (Fin d) (Fin d) A} (hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A))
    (hΓ : MatIn (Ideal.span {π}) (Γ - 1))
    (hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A))
    (y : ℕ) (U : Matrix (Fin d) (Fin d) A) : ∃ R : Matrix (Fin d) (Fin d) A,
      Γ * (π ^ y • U).map σ - π ^ y • U = π ^ y • (ev y • U + π • R) := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hσπ y)
  have hK : MatIn (Ideal.span {π}) (Γ * U.map σ - U) := by
    have e : Γ * U.map σ - U = (Γ - 1) * U.map σ + (U.map σ - U) := by
      rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [e]
    refine (MatIn.mul_right hΓ).add (fun i j => ?_)
    rw [Matrix.sub_apply, Matrix.map_apply]
    exact hσ (U i j)
  obtain ⟨K, hK'⟩ := hK.exists_smul
  refine ⟨(ev y + 1) • K + t • U + (π * t) • K, ?_⟩
  have e1 : σ (π ^ y) = (ev y + 1) * π ^ y + t * π ^ (y + 1) := by rw [ht]; ring
  have e2 : Γ * U.map σ = U + π • K := by rw [← hK']; abel
  rw [map_smul_ring, Matrix.mul_smul, e2, e1]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring
end DualFramesAlt.FrameAbs
