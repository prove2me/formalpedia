-- Prove2me | solution 1 for GlobalTheory.Pdv.KerScale.prSC_scB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:26:37.40248+00:00
-- url     : https://prove2.me/submissions/94af60e7-f5b5-45da-ade7-5d5c18229b2e

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNatCastEqOne
import Definitions.hex_51.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntryHypOfTrueColumnChoicesStatement
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedThKerEntC
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoicesKernelDatumAdaptedBases
import Theorems.hex_51.hex_7e.Thm_GlobalTheory_Pdv_KerScale_canM_scale
import Theorems.hex_55.hex_40.Thm_GlobalTheory_Pdv_KerScale_srcFun_scB
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pdv GlobalTheory.Pdv.KerScale
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G Formalism.L2.Ker Classical
variable {D : D7} (P : Examples₂.EntPl D) (O : ∀ u μ, GL3Theta.LiftObj D (D.chTw u μ)) (B : PlaceMatrixFamily D)
  (a : ∀ w : D.what₂.places.Pl, D.what₂.Word → D.what₂.Tup → D.what₂.Tau → Cw D w)
namespace GlobalTheory.Pdv.KerScale
theorem _root_.solution (hC : CanOnto P) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (hi : i < D.R.m)
    (c : (D.chTw u μ).cls i) (v : ValQ O u μ i) (φ : MvPolynomial ((Bool × HH D) × ℕ × Fin (D.R.N i)) (Cw D w)) :
    prSC P O (scB a B) u μ w i c v φ = ((∏ τ, ((a w u μ τ ^ i) ^ D.R.N i) ^ (-(D.chTw u μ).sSharp i τ)) *
      ∏ z, (a w u μ (tauPl D z) ^ i) ^ (nuD D u i z).card) * prSC P O B u μ w i c v φ := by
  have e : srcFun P (scB a B) u μ w i c (secC O u μ i v) = ((∏ τ, ((a w u μ τ ^ i) ^ D.R.N i) ^ (-(D.chTw u μ).sSharp i τ)) *
      ∏ z, (a w u μ (tauPl D z) ^ i) ^ (nuD D u i z).card) • srcFun P B u μ w i c (secC O u μ i v) := by
    funext y
    rw [srcFun_scB, canM_scale w (D.R.N i) (nuD D u i) (fun τ => a w u μ τ ^ i) (canS_of P B hC u μ w i hi c _) y, Pi.smul_apply,
      smul_eq_mul, mul_assoc]
  show canInv D w (D.R.N i) (nuD D u i) (srcFun P (scB a B) u μ w i c (secC O u μ i v)) φ = _ *
    canInv D w (D.R.N i) (nuD D u i) (srcFun P B u μ w i c (secC O u μ i v)) φ
  rw [e, map_smul, LinearMap.smul_apply, smul_eq_mul]
end GlobalTheory.Pdv.KerScale
