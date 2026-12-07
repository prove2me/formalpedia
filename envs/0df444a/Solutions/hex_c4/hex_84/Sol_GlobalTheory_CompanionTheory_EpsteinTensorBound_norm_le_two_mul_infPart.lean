-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinTensorBound.norm_le_two_mul_infPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:21.807059+00:00
-- url     : https://prove2.me/submissions/c92399f2-57ce-403e-9505-2e5dae72382e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ce.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsteinSeriesAbsoluteConvergence
import Theorems.hex_c5.hex_e1.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_lrow_apply
import Theorems.hex_90.hex_1f.Thm_GlobalTheory_CompanionTheory_EpsteinTensorBound_exists_half_le_row
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_67.hex_97.Thm_GroundTheory_Global_norm_le_norm_homeomorphMixedSpace
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinTensorBound
open Ad3.R GroundTheory.Automorphic.Adele2 IdeleGroup
namespace GlobalTheory.CompanionTheory.EpsteinTensorBound
theorem _root_.solution (z : Jd) {κ : G2} (hκ : κ ∈ (maxCompact : Subgroup G2)) :
    ‖((toInfinite ℚ z : (InfiniteAdeleRing ℚ)ˣ) : InfiniteAdeleRing ℚ) default‖ ≤
      2 * ‖Adele2.infPart (lrow z κ)‖ := by
  obtain ⟨j, hj⟩ := exists_half_le_row hκ
  have h1 : ‖(lrow z κ j).1 default‖ ≤ ‖Adele2.infPart (lrow z κ)‖ :=
    (norm_le_norm_homeomorphMixedSpace _ _).trans (norm_le_pi_norm (Adele2.infPart (lrow z κ)) j)
  have h2 : (lrow z κ j).1 default = (z : 𝔸[ℚ]).1 default *
      ((κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 j).1 default := by
    rw [lrow_apply]; rfl
  rw [h2, norm_mul] at h1
  have h3 : ‖(z : 𝔸[ℚ]).1 default‖ * (1 / 2) ≤ ‖(z : 𝔸[ℚ]).1 default‖ *
      ‖((κ : Matrix (Fin 2) (Fin 2) 𝔸[ℚ]) 1 j).1 default‖ :=
    mul_le_mul_of_nonneg_left hj (norm_nonneg _)
  change ‖(z : 𝔸[ℚ]).1 default‖ ≤ _
  linarith
end GlobalTheory.CompanionTheory.EpsteinTensorBound
