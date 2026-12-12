-- Prove2me | solution 1 for GlobalTheory.BotCosetValue.unitChar_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:01:17.349657+00:00
-- url     : https://prove2.me/submissions/2e4058db-d2ec-4bce-86c0-3cc406d7f5d6

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleLevelFixesVector
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_10.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatLConjIIffHform
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_bb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardPairSecondUnitBlockCosetRootOfUnity
import Theorems.hex_ff.hex_74.Thm_GlobalTheory_BotCosetValue_exists_one_add
import Theorems.hex_23.hex_d2.Thm_GlobalTheory_BotCosetValue_det_sub_mem
import Theorems.hex_f8.hex_1d.Thm_GlobalTheory_BotCosetValue_ring_fin
import Theorems.hex_38.hex_83.Thm_GlobalTheory_BotCosetValue_unitChar_eq
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_6a.hex_d9.Thm_Formalism_FourierDecayAlt_P_A5x7_det_sub_mem
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_c4.hex_9f.Thm_GlobalTheory_BotFinLevel_inId_mul
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_FrameIdeal_inId_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b6.hex_54.Thm_GlobalTheory_PlaceCoord_toEAf_mem
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_8f.hex_a2.Thm_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_toEAf_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.BotCosetValue
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle Formalism.L2.DIV GlobalTheory.StdFrames
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E
namespace GlobalTheory.BotCosetValue
theorem _root_.solution {e : Formalism.L2.Theta.AE D} {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) {c : Pl D.host.E → ℕ}
    (hc : ∀ w ∈ P, 1 ≤ c w) {ν : (Formalism.L2.Theta.AE D)ˣ →* Circle} {νH : Formalism.L2.Host.HChar D.host.E} (hν : ChrEq ν νH)
    (hl : ∀ w ∈ P, νH.LevelLe w (c w)) {k : ℕ} {M N : Matrix (Fin k) (Fin k) (Lev.EAf D)} (hN : IsIntM N)
    (h : ∀ i j, GlobalTheory.FrameIdeal.InId (F := D.host.F) (modul P c) (M i j - N i j)) {x : (Formalism.L2.Theta.AE D)ˣ}
    (hx : IsUnitDet e N x) : unitChar ν e M = (((ν x)⁻¹ : Circle) : ℂ) := by
  have hE := StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta.toEAf_mem he
  have hee : toEAf D e * toEAf D e = toEAf D e := by rw [← RingHom.map_mul, GlobalTheory.PlaceDatum.idemSum_mul_self he]
  have hd : GlobalTheory.FrameIdeal.InId (F := D.host.F) (modul P c) (M.det - N.det) := det_sub_mem _ _ hN h
  obtain ⟨z, z1, z2, z3, z4⟩ := exists_one_add he hc hν hl (GlobalTheory.FrameIdeal.inId_mul (mul_mem hE hx.2.2) hd)
    (by rw [← mul_assoc, ← mul_assoc, hee])
  have hv : (1 - toEAf D e + toEAf D e * N.det) * toEAf D ((x⁻¹ : (Formalism.L2.Theta.AE D)ˣ) : Formalism.L2.Theta.AE D) = 1 := by
    rw [← hx.2.1, ← RingHom.map_mul, Units.mul_inv, RingHom.map_one]
  have hM : IsUnitDet e M (x * z) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_mul, RingHom.map_mul, hx.1, z1, one_mul]
    · rw [Units.val_mul, RingHom.map_mul, hx.2.1, z2]
      exact ring_fin hv
    · rw [mul_inv, Units.val_mul, RingHom.map_mul]
      exact mul_mem hx.2.2 z3
  rw [unitChar_eq ν hM, map_mul, z4, mul_one]
end GlobalTheory.BotCosetValue
