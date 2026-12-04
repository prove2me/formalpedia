-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_supp_local_d3e8f5fcaded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:06:47.976645+00:00
-- url     : https://prove2.me/submissions/f789dc54-dbdf-4c2c-bc0e-e93623d1cdee

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_db.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SpecialLinearMulApplyZeroZero
import Theorems.hex_ea.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_mul_136106904d3d
import Theorems.hex_57.hex_f6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Gard_toM_one_697b73dd402b
import Theorems.hex_9f.hex_fa.Thm_CompanionTheory_D_gk_admitted_Gard_emb_toM
import Theorems.hex_4d.hex_c3.Thm_CompanionTheory_D_gk_admitted_Gard_isCompact_mul_inv
import Theorems.hex_98.hex_1a.Thm_CompanionTheory_D_gk_admitted_Gard_toM_mul
import Theorems.hex_11.hex_f4.Thm_CompanionTheory_D_gk_admitted_Gard_toM_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open MeasureTheory Topology Set Filter CompanionTheory.D.gk.admitted.Gard
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
variable {hG : IsLinRed G} {hcl : IsClosed G}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
theorem _root_.solution {f : Matrix (Fin n) (Fin n) ℂ → ℝ} {S : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hS : IsCompact S) (hd : ∀ B ∈ S, B.det ≠ 0) (hfS : ∀ y, f y ≠ 0 → y ∈ S) (g₀ : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U ∈ 𝓝 g₀, ∃ C : Set (GT hG hcl), IsCompact C ∧ ∀ g ∈ U, ∀ x ∉ C, f (toM x⁻¹ * g) = 0 := by
  refine ⟨Metric.closedBall g₀ 1, Metric.closedBall_mem_nhds _ one_pos, _,
    emb_toM.isCompact_preimage (isCompact_mul_inv (isCompact_closedBall g₀ 1) hS hd), fun g hg x hx => ?_⟩
  by_contra h
  have hB := hfS _ h
  refine hx ⟨(g, toM x⁻¹ * g), ⟨hg, hB⟩, ?_⟩
  have hu : IsUnit (toM x⁻¹ * g).det := isUnit_iff_ne_zero.2 (hd _ hB)
  have e : g = toM x * (toM x⁻¹ * g) := by
    rw [← Matrix.mul_assoc, ← toM_mul, mul_inv_cancel, toM_one, Matrix.one_mul]
  show g * (toM x⁻¹ * g)⁻¹ = toM x
  calc g * (toM x⁻¹ * g)⁻¹ = toM x * (toM x⁻¹ * g) * (toM x⁻¹ * g)⁻¹ := by rw [← e]
    _ = toM x := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Gard
