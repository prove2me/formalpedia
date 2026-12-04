-- Prove2me | solution 1 for GlobalTheory.KernelSeminorm.sobO_dvL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:16:28.743377+00:00
-- url     : https://prove2.me/submissions/8f0ed72e-989e-4010-a382-6e70ba973ae1

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_2e.hex_20.Thm_GlobalTheory_KernelSeminorm_dv_letter
import Theorems.hex_73.hex_75.Thm_GlobalTheory_KernelSeminorm_exists_coord
import Theorems.hex_80.hex_f3.Thm_Formalism_DivisionValues_exponent_index_lattice_coe_natCast
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_48.hex_9f.Thm_GlobalTheory_DualPairCompare_exists_coord
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_1a.hex_1c.Thm_GlobalTheory_Size_sobO_add_le
import Theorems.hex_ed.hex_67.Thm_GlobalTheory_Size_sobO_heisDer_le
import Theorems.hex_4f.hex_34.Thm_GlobalTheory_Size_sobO_smul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.FockCompare GlobalTheory.OrientedHeis GlobalTheory.ThetaGrowth GlobalTheory.Grow GlobalTheory.Size
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
namespace GlobalTheory.KernelSeminorm
theorem _root_.solution (hc : Chart θ σ) (hψ : IsStdChar D ψ (-1)) (p : ℕ) {ρ : ℝ≥0} {z : RW T S} (hz : ‖z‖ ≤ ρ)
    (m : thetaSub ψ S T) : sobO ψ θ μ 𝓕 p (dvL hc hψ S T z m).1 ≤
      (Fintype.card (D.what₂.Tau × Fin T.rank × Fin S.rank × Bool) * ρ : ℝ≥0) * sobO ψ θ μ 𝓕 (p + 1) m.1 := by
  obtain ⟨c, h1, rfl⟩ := exists_coord z
  rw [map_sum, LinearMap.sum_apply]
  refine (Finset.le_sum_of_subadditive (fun m : thetaSub ψ S T => sobO ψ θ μ 𝓕 p m.1) ?_
    (fun x y => sobO_add_le hψ hc.inf x.2 y.2 p) _ _).trans ((Finset.sum_le_card_nsmul _ _
      (ρ * sobO ψ θ μ 𝓕 (p + 1) m.1) fun a _ => ?_).trans_eq ?_)
  · have := sobO_smul (ψ := ψ) (θ := θ) (μ := μ) (𝓕 := 𝓕) (f := 0) p 0
    rw [zero_smul, enorm_zero, zero_mul] at this
    exact this.le
  · rw [map_smul, LinearMap.smul_apply]
    change sobO ψ θ μ 𝓕 p ((c a : ℂ) • dv θ σ S T (letter a) m.1) ≤ _
    rw [sobO_smul, dv_letter hc hψ]
    refine mul_le_mul' ?_ (sobO_heisDer_le p a)
    rw [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real]
    exact (h1 a).trans hz
  · rw [nsmul_eq_mul, Finset.card_univ, ENNReal.coe_mul, ENNReal.coe_natCast, mul_assoc]
end GlobalTheory.KernelSeminorm
