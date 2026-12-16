-- Prove2me | solution 1 for GlobalTheory.KJAvg.eq_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:01:06.33319+00:00
-- url     : https://prove2.me/submissions/b39383e2-f636-4611-8604-5466ff8783cb

import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_86.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BranchingMultiplicityOneUnitaryFamiliesStatement
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameValuesPolynomialDetStableHomogeneousStatement
import Definitions.hex_77.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAverageTranslateEqSmulBranchingMap
import Theorems.hex_f5.hex_b7.Thm_GlobalTheory_KJAvg_blk_castSucc
import Theorems.hex_76.hex_dd.Thm_GlobalTheory_KJAvg_blk_castSucc_last
import Theorems.hex_06.hex_35.Thm_GlobalTheory_KJAvg_blk_last
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_ec.hex_61.Thm_Formalism_FourierDecayAlt_P_LastBlockReversal_blk_last
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.KJAvg
open GlobalTheory.BranchFormula
namespace GlobalTheory.KJAvg
theorem _root_.solution {n : ℕ} {A' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (h : IsBlock (rfl : n + 1 = n + 1) A' A 1) : A' = blk A := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rw [blk_last]; exact h.2.2
    | cast b => rw [(blk_castSucc_last A b).2]; exact (h.2.1 b).2
  | cast a =>
    induction j using Fin.lastCases with
    | last => rw [(blk_castSucc_last A a).1]; exact (h.2.1 a).1
    | cast b => rw [blk_castSucc]; exact h.1 a b
end GlobalTheory.KJAvg
