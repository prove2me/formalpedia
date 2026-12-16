-- Prove2me | solution 1 for GlobalTheory.Core.Mi.LatMatch.idV_dI_pow_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:07:04.031487+00:00
-- url     : https://prove2.me/submissions/9207b0c0-5e78-4f3b-8cfd-735bdbcddf79

import Definitions.hex_6f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormOneAtOne
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NotLineLatAtZero
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TmulOneMemIntAt
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionLocallyPrincipal
import Definitions.hex_3e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitIdealCompletionAtPlaceEqIntegralAdelesAtPlac
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_72.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InverseDifferentPowCompletionTrivialAtSplitPlace
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_Core_Mi_LatMatch_DiUnit_mul_eq_one
import Theorems.hex_89.hex_e8.Thm_GlobalTheory_Core_Mi_LatMatch_DiUnit_pow_eq_one
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Core_Mi_LatMatch_DiUnit_inv_eq_one
import Theorems.hex_76.hex_2d.Thm_GlobalTheory_Core_Mi_LatMatch_DiUnit_AAbar_eq_one
import Theorems.hex_6e.hex_ad.Thm_GlobalTheory_Core_Mi_LatMatch_DiUnit_fractionalIdealCompletion_xi0Span_eq_unit_at_splitPlace
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_Core_Mi_LatMatch_DiUnit_AA_eq_one
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
noncomputable section
open GlobalTheory.Core.Mi.LatMatch.DiUnit
namespace GlobalTheory.Core.Mi.LatMatch
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k), p.UnitAA → ∀ (n : ℕ) (a : AE D), (a ∈ idV (dI D ^ n) p.v ↔ a ∈ intAt D (· = p.v)) ∧ (a ∈ idV (dI D ^ n)⁻¹ p.v ↔ a ∈ intAt D (· = p.v)) := by
  intro D k _ _ _ _ p hp n a
  have hd : idV (dI D) p.v = idV 1 p.v := by
    have hA := AA_eq_one p hp
    unfold GlobalTheory.SeeSaw.dI
    exact mul_eq_one (mul_eq_one (fractionalIdealCompletion_xi0Span_eq_unit_at_splitPlace p hp) hA) (AAbar_eq_one hA)
  have h1 := pow_eq_one hd n
  have h2 := inv_eq_one h1
  exact ⟨by rw [h1, GlobalTheory.SeeSaw.idV_one_eq_intAt], by rw [h2, GlobalTheory.SeeSaw.idV_one_eq_intAt]⟩
end GlobalTheory.Core.Mi.LatMatch
