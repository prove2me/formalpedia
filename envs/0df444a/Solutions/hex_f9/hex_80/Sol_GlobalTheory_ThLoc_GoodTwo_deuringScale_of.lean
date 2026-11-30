-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.deuringScale_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:04:05.740591+00:00
-- url     : https://prove2.me/submissions/c103b63e-0537-406b-bfb9-6a2b9d4c1ddf

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_f0.hex_96.Thm_Formalism_L2_Th1_F_discNeZero
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO



set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (hT : Twist) : DeuringScale := by
  intro L ι W hΔ hj
  have hd : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := Formalism.L2.Th1.F.discNeZero L
  have hdι : ι (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = (ι L.g₂) ^ 3 - 27 * (ι L.g₃) ^ 2 := by
    simp [map_sub, map_mul, map_pow, map_ofNat]
  have hd' : (ι L.g₂) ^ 3 - 27 * (ι L.g₃) ^ 2 ≠ 0 := by
    rw [← hdι]; exact (map_ne_zero ι).mpr hd
  have hjι : ι (jInv L) = 1728 * (ι L.g₂) ^ 3 / ((ι L.g₂) ^ 3 - 27 * (ι L.g₃) ^ 2) := by
    unfold jInv
    rw [map_div₀, hdι]
    simp [map_mul, map_pow, map_ofNat]
  have hrel : W.c₄ ^ 3 * ((ι L.g₂) ^ 3 - 27 * (ι L.g₃) ^ 2) = 1728 * (ι L.g₂) ^ 3 * W.Δ := by
    rw [hj, hjι]
    field_simp
  obtain ⟨u, hu, h4, h6⟩ := hT ℂ_[2] W (ι L.g₂) (ι L.g₃) hΔ hd' hrel
  have hu' : ι.symm u ≠ 0 := by
    intro h0
    apply hu
    have := congrArg ι h0
    simpa using this
  have hc : (ι.symm u)⁻¹ ≠ 0 := inv_ne_zero hu'
  have hH := Formalism.L2.Th1.F.homogeneity L (ι.symm u)⁻¹ hc
  refine ⟨(ι.symm u)⁻¹, hc, ?_, ?_⟩
  · rw [hH.2.2.2.2.2.2.2.2.2.1, h4]
    simp [map_mul, map_pow, inv_pow, inv_inv]
  · rw [hH.2.2.2.2.2.2.2.2.2.2, h6]
    simp [map_mul, map_pow, inv_pow, inv_inv]
end GlobalTheory.ThLoc.GoodTwo
