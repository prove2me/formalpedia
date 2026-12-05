-- Prove2me | solution 1 for GlobalTheory.MomT.PtMoments.norm_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:16:58.891233+00:00
-- url     : https://prove2.me/submissions/bbae3162-eaa3-4e3d-b238-0f667bea9e4f

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_0d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRational
import Definitions.hex_93.hex_27.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MonomialEqSumJet
import Definitions.hex_c0.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissibleLatticeBasisExistsStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_a6.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsLocallyConstantToZModPow
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_7d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoLatticesFormTaylorCorrespondStatement
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Theorems.hex_76.hex_e2.Thm_GlobalTheory_MomT_PtMoments_norm_int_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.PtMoments
variable {p : ℕ} [Fact p.Prime]
variable (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
theorem solution {E : Type} [Field E] [NumberField E] (ψ : E →+* ℂ_[p]) (x y : 𝓞 E) (h : x * y = (p : 𝓞 E))
    (hc : IsCoprime x y) (hx : ‖ψ (x : E)‖ < 1) : ‖ψ ((x : E) ^ 2)‖ ≤ (p : ℝ) ^ (-(2 * (1 : ℕ) : ℤ)) := by
  obtain ⟨u, v, huv⟩ := hc
  have h1 : ψ u * ψ x + ψ v * ψ y = 1 := by
    have := congrArg (fun z : 𝓞 E => ψ (z : E)) huv
    simpa using this
  have h2 : ψ x * ψ y = p := by
    have := congrArg (fun z : 𝓞 E => ψ (z : E)) h
    simpa using this
  have hy : 1 ≤ ‖ψ y‖ := by
    by_contra hn
    have h3 := IsUltrametricDist.norm_add_le_max (ψ u * ψ x) (ψ v * ψ y)
    rw [h1, norm_one, norm_mul, norm_mul] at h3
    refine absurd h3 (not_le.2 (max_lt ?_ ?_))
    · exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int_le ψ u) (norm_nonneg _) hx
    · exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int_le ψ v) (norm_nonneg _) (not_le.1 hn)
  have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have h4 : ‖ψ x‖ ≤ (p : ℝ)⁻¹ := by
    rw [← hp, ← h2, norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) hy
  rw [map_pow, norm_pow]
  calc _ ≤ ((p : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    _ = _ := by simp [zpow_ofNat]
