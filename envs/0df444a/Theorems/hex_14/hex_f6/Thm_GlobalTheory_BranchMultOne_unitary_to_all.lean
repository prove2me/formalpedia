-- Prove2me | Theorems.hex_14.hex_f6.Thm_GlobalTheory_BranchMultOne_unitary_to_all
-- name    : GlobalTheory.BranchMultOne.unitary_to_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:41:50.04861+00:00
-- url     : https://prove2.me/theorems/14f601bb-9789-539e-85b5-12e46dfcbf53
-- title:
--   Branch Mult One: unitary to all
-- statement:
--   The Branch Mult One construction uses the unitary to all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSmulOfUnitaryEquivariant.lean#L87-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqSmulOfUnitaryEquivariant.lean#L87-L139

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_2e.hex_36.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BrEqv
import Definitions.hex_79.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EquivariantMapEqSmul
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RowActCoefPolyAndUnitaryDense
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_5c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapFnOfEqValC
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSmulOfUnitaryEquivariant
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
open GlobalTheory GlobalTheory.BranchMultOne
open Formalism.BasicNotions

theorem GlobalTheory.BranchMultOne.unitary_to_all {N n : ℕ} (hN : N = n + 1) (lam : DomWeight N) (sg : DomWeight n)
    (u : delSq ℂ N lam →ₗ[ℂ] delSq ℂ n sg)
    (E : MvPolynomial (Fin N × Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin n × Fin n) ℂ)
    (hE : ∀ f : delSq ℂ N lam, E f.1 = (u f).1)
    (hu : ∀ k ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ kt : Matrix (Fin N) (Fin N) ℂ, GlobalTheory.BranchFormula.IsBlock hN kt k 1 →
      ∀ f f' : delSq ℂ N lam, f'.1 = Formalism.GradedWeylDivisibility.rowAct ℂ kt f.1 →
        k.det ^ lam.detShift • (u f').1 = k.det ^ sg.detShift • Formalism.GradedWeylDivisibility.rowAct ℂ k (u f).1)
    (g : Matrix (Fin n) (Fin n) ℂ) (hg : g.det ≠ 0) (f : MvPolynomial (Fin N × Fin N) ℂ) (hf : f ∈ delSq ℂ N lam) :
    g.det ^ lam.detShift • E (Formalism.GradedWeylDivisibility.rowAct ℂ (blkMat N n g) f) =
      g.det ^ sg.detShift • Formalism.GradedWeylDivisibility.rowAct ℂ g (E f) := by sorry
