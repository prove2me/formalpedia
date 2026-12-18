-- Prove2me | solution 1 for GlobalTheory.TwV.DelA.blk_scal_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:17:04.668521+00:00
-- url     : https://prove2.me/submissions/62d77943-1cfd-4703-ac6e-1a34b5c01617

import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_c4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryBlockMatricesReadInPlaceFieldStatement
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_75.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealisingPolynomialBlockwiseHomogeneousStatement
import Definitions.hex_40.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearChoiceEqRealisingPolynomialStatement
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_5d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleFrameScalarOddPositionsDet
import Theorems.hex_8b.hex_48.Thm_P2M_GlobalTheory_TwV_DelA_zpow_toNat_div__dadba770d7ff
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
namespace GlobalTheory.TwV.DelA
theorem _root_.solution {K : Type} [Field K] (c δ : K) (hc : c ≠ 0) (hδ : δ ≠ 0) (N : ℕ) (hN : 1 ≤ N) (cM sz : ℤ)
    (h0 : 0 ≤ (N : ℤ) * cM - sz) :
    ((c * δ⁻¹) ^ (N - 1)) ^ ((N : ℤ) * cM - sz).toNat *
      ((δ⁻¹) ^ (cM - sz).toNat * ((c * δ⁻¹) ^ N) ^ (cM - (N : ℤ) * cM + sz).toNat) *
      ((δ⁻¹) ^ (-(cM - sz)).toNat * ((c * δ⁻¹) ^ N) ^ (-(cM - (N : ℤ) * cM + sz)).toNat)⁻¹ =
    c ^ sz * δ ^ (-cM) := by
  have hκ : c * δ⁻¹ ≠ 0 := mul_ne_zero hc (inv_ne_zero hδ)
  have hd : δ⁻¹ ≠ 0 := inv_ne_zero hδ
  have hκN : (c * δ⁻¹) ^ N ≠ 0 := pow_ne_zero _ hκ
  have e1 : ((c * δ⁻¹) ^ (N - 1)) ^ ((N : ℤ) * cM - sz).toNat = (c * δ⁻¹) ^ (((N : ℤ) - 1) * ((N : ℤ) * cM - sz)) := by
    rw [← pow_mul, ← zpow_natCast]
    congr 1
    push_cast [Int.toNat_of_nonneg h0, Nat.cast_sub hN]
    ring
  calc _ = ((c * δ⁻¹) ^ (N - 1)) ^ ((N : ℤ) * cM - sz).toNat *
        ((δ⁻¹) ^ (cM - sz).toNat * ((δ⁻¹) ^ (-(cM - sz)).toNat)⁻¹) *
        (((c * δ⁻¹) ^ N) ^ (cM - (N : ℤ) * cM + sz).toNat * (((c * δ⁻¹) ^ N) ^ (-(cM - (N : ℤ) * cM + sz)).toNat)⁻¹) := by
          ring
    _ = (c * δ⁻¹) ^ (((N : ℤ) - 1) * ((N : ℤ) * cM - sz)) * (δ⁻¹) ^ (cM - sz) *
        (c * δ⁻¹) ^ ((N : ℤ) * (cM - (N : ℤ) * cM + sz)) := by
          rw [zpow_toNat_div' _ hd, zpow_toNat_div' _ hκN, e1, ← zpow_natCast (c * δ⁻¹) N, ← zpow_mul]
    _ = c ^ (((N : ℤ) - 1) * ((N : ℤ) * cM - sz) + (N : ℤ) * (cM - (N : ℤ) * cM + sz)) *
        δ ^ (-(((N : ℤ) - 1) * ((N : ℤ) * cM - sz)) + -(cM - sz) + -((N : ℤ) * (cM - (N : ℤ) * cM + sz))) := by
          rw [mul_zpow, mul_zpow, inv_zpow', inv_zpow', inv_zpow', zpow_add₀ hc, zpow_add₀ hδ, zpow_add₀ hδ]
          ring
    _ = _ := by
          congr 2 <;> ring
end GlobalTheory.TwV.DelA
