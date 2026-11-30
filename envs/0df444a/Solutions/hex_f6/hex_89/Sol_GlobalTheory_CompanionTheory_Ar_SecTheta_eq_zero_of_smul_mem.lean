-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.eq_zero_of_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:27:16.499853+00:00
-- url     : https://prove2.me/submissions/99ed5857-3f85-43d2-80a9-70ee30a099c8

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) (hΛ : DiscreteTopology Λ)
    (w : Fin g → ℂ) (hm : ∀ t : ℂ, t • w ∈ Λ) : w = 0 := by
  by_contra hw
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (isOpen_discrete ({0} : Set Λ)) 0 rfl
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hp : 0 < ε / (2 * ‖w‖) := by positivity
  have h1 : (⟨((ε / (2 * ‖w‖) : ℝ) : ℂ) • w, hm _⟩ : Λ) ∈ Metric.ball (0 : Λ) ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist (((ε / (2 * ‖w‖) : ℝ) : ℂ) • w) 0 < ε
    rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    have : ε / (2 * ‖w‖) * ‖w‖ = ε / 2 := by field_simp
    rw [this]
    linarith
  have h2 : ((ε / (2 * ‖w‖) : ℝ) : ℂ) • w = 0 := congrArg Subtype.val (hb h1)
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact hp.ne' (Complex.ofReal_eq_zero.1 h3)
  · exact hw h3
end GlobalTheory.CompanionTheory.Ar.SecTheta
