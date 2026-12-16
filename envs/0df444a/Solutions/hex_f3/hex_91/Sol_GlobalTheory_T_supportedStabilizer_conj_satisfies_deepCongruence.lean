-- Prove2me | solution 1 for GlobalTheory.T.supportedStabilizer_conj_satisfies_deepCongruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:59:21.201965+00:00
-- url     : https://prove2.me/submissions/cca12d13-8c16-435d-b978-7106ae877e8c

import Mathlib
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportedStabilizerConjSatisfiesDeepCongruence
import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SupportedStabilizerConjSatisfiesDeepCongruenceStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_82.hex_ac.Thm_GlobalTheory_Core_Mi_KTwoAwayLevel_k2cong_conj_of_grpAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (latV Moves MonoAt OrthAt PrimAt idAt intAt grpAt colMul Lat SplitPt GoodBF GluedCore IsSumFrame)
open GlobalTheory.SeeSaw (idV dI FI)
open ValuativeRel
open GlobalTheory.Core.Mi.LatMatch
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D) (u : D.what₂.Word) (v : GlobalTheory.FinPl.Pl D), ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.F) ∉ v.asIdeal → ∀ κ : GA D (D.sp.Y 0), κ ∈ grpAt (D.sp.Y 0) (· = v) → (iotaX X h κ).2 ∈ X.B.I.Kset → K2cong X.B.I X.B.g X.e0 X.z0 X.bw ((X.xu u)⁻¹ * (iotaX X h κ).2 * X.xu u) := by
  first | exact @GlobalTheory.Core.Mi.KTwoAwayLevel.k2cong_conj_of_grpAt | exact GlobalTheory.Core.Mi.KTwoAwayLevel.k2cong_conj_of_grpAt | (intros; apply GlobalTheory.Core.Mi.KTwoAwayLevel.k2cong_conj_of_grpAt <;> assumption)
end _root_.GlobalTheory.T
