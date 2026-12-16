-- Prove2me | solution 1 for GlobalTheory.HarmKStab.genOp_mem_tensHarm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:12.819095+00:00
-- url     : https://prove2.me/submissions/7903a396-2da0-415e-925b-788bf54291b4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_eb.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffPartLe
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryWStatement
import Definitions.hex_56.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdaptedFrame
import Definitions.hex_7a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensInclInjective
import Definitions.hex_97.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBMatchedThetaLocal
import Definitions.hex_57.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStableStatement
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActDualPairCommutingLieActions
import Definitions.hex_81.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedHarmonicPolynomialVanishing
import Theorems.hex_c0.hex_3b.Thm_GlobalTheory_HarmKStab_atPl_mem_tensHarm
import Theorems.hex_a4.hex_b7.Thm_GlobalTheory_FockBottom_genOp_apply
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl
noncomputable section
open scoped Classical
open GlobalTheory GlobalTheory.HarmKStab
variable {P Q R S : ℕ}
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.HarmKStab
theorem _root_.solution (x : InfinitePlace F → ℚ) (c : InfinitePlace F → ℂ) (Yg : InfinitePlace F → Mat R S)
    (hY : ∀ w, IsKC (Yg w)) {T : Tens F P Q R S} (hT : T ∈ tensHarm F P Q R S x) :
    GlobalTheory.FockBottom.genOp P Q c Yg T ∈ tensHarm F P Q R S x := by
  rw [GlobalTheory.FockBottom.genOp_apply]
  exact Submodule.sum_mem _ fun w _ =>
    Submodule.add_mem _ (atPl_mem_tensHarm F x w (Yg w) (hY w) hT) (Submodule.smul_mem _ _ hT)
end GlobalTheory.HarmKStab
