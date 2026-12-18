-- Prove2me | Theorems.hex_20.hex_89.Thm_GlobalTheory_TwV_DelA_cKs_unit_indep
-- name    : GlobalTheory.TwV.DelA.cKs_unit_indep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:47:42.803484+00:00
-- url     : https://prove2.me/theorems/2089bd2e-e8a8-5b3e-962f-97ce4d56c702
-- title:
--   Del A: c Ks unit indep
-- statement:
--   The Del A construction uses the c Ks unit indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepDeterminantConstantUnitIndependent.lean#L16-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepDeterminantConstantUnitIndependent.lean#L16-L81

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_db.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteChartBasisOrthonormalLevelIndependent
import Definitions.hex_09.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalChartBasisDetNormOneStatement
import Definitions.hex_a5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormDerivationGeneratorsEqOneAtSiteStatement
import Definitions.hex_2d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatricesStatement
import Definitions.hex_ec.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormSiteCoordinateScaleEqOneStatement
import Definitions.hex_cf.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmTypeEmbeddingsNormOneEqOneStatement
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepDeterminantConstantUnitIndependent
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.cKs_unit_indep : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => S.Pos → ∀ ι : ℂ →+* ℂ_[D.what₂.places.resChar w], (∀ z : TaylorLogMetric.Qbar, ι z = S.lam z) → ∀ j (hj : j + 1 ≤ D.R.m) (a : Lv.comp j) (a' : Lv.comp (j + 1)), ‖cKs S ι j hj a a'‖ = 1 ∧ ι (kS J j (Nat.le_of_succ_le hj) a * cOp (sysS H X std) D (hT.gat_pos u w hg) j (t.O u μ).dgen) ≠ 0 ∧ ∀ b b', cKs S ι j hj b b' = cKs S ι j hj a a') := by sorry
