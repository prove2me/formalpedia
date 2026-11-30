-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_PairMk_proof_6fa8d3591794
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:39:58.228324+00:00
-- url     : https://prove2.me/submissions/175971dc-da05-45e8-bd8e-56f4fd0ebcfe

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_37.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PPairMk
import Theorems.hex_b2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
import Theorems.hex_07.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_smul_0b7abe7d8fda
import Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.FSInv
open CP
namespace GroundTheory.Heights₂.Heights.FSInv
namespace PairMk
theorem _root_.solution : PairMk.Statement := by
  intro N n P Q hP hQ v hv
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have hPe : eval ((a : ℂ) • v) P = (a : ℂ) ^ n * eval v P :=
    evalAt_smul (RingHom.id ℂ) ((mem_homogeneousSubmodule _ _).mp hP) (a : ℂ) v
  have hQe : eval ((a : ℂ) • v) Q = (a : ℂ) ^ n * eval v Q :=
    evalAt_smul (RingHom.id ℂ) ((mem_homogeneousSubmodule _ _).mp hQ) (a : ℂ) v
  rw [fsPair, ← ha, Units.smul_def, hPe, hQe, euclideanNorm_smul]
  have ha0 : (a : ℂ) ≠ 0 := a.ne_zero
  have hA : ((‖(a : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ha0).ne'
  have hN : ((norm2 v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (euclideanNorm_pos hv).ne'
  have hc : conj (a : ℂ) ^ n * (a : ℂ) ^ n = ((‖(a : ℂ)‖ : ℝ) : ℂ) ^ (2 * n) := by
    rw [← mul_pow, Complex.conj_mul', ← pow_mul]
  push_cast
  rw [div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hA hN)) (pow_ne_zero _ hN), map_mul, map_pow,
    mul_pow, ← hc]
  ring
end PairMk
end GroundTheory.Heights₂.Heights.FSInv
