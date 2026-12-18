-- Prove2me | Theorems.hex_37.hex_98.Thm_GlobalTheory_TwV_DelB_reV_pull_submatrix
-- name    : GlobalTheory.TwV.DelB.reV_pull_submatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:29:03.920734+00:00
-- url     : https://prove2.me/theorems/3798f09f-48be-5868-a5d5-281c86d8b2ae
-- title:
--   Del B: re V pull submatrix
-- statement:
--   The Del B construction uses the re V pull submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleKernelEqSmulPullbackClassKernel.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LatticeTupleKernelEqSmulPullbackClassKernel.lean#L14-L19

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_e0.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaKernelFunctionAdelicPointsEqPullbackClassKeStatement
import Definitions.hex_d5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelFunctionLatticeTuplePairEqAdelicStatement
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicCharactersAtDetRationalIsometryRepLevelStatement
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanksStatement
import Definitions.hex_8e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleKernelEqSmulPullbackClassKernel
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB

theorem GlobalTheory.TwV.DelB.reV_pull_submatrix {D : D7} (T : TaylorLogMetric.Tor D) {a b N N' : ℕ} (ha : a = N) (hb : b = N')
    (e : Matrix (Fin N) (Fin N) D.host.E) (e' : Matrix (Fin N') (Fin N') D.host.E) (G : TaylorLogMetric.VC D N N' → ℂ) :
    reV ha hb (TaylorLogMetric.pull D T e e' G) =
      TaylorLogMetric.pull D T (e.submatrix (Fin.cast ha) (Fin.cast ha)) (e'.submatrix (Fin.cast hb) (Fin.cast hb)) (reV ha hb G) := by sorry
