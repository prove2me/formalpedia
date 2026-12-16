-- Prove2me | solution 1 for P2M_GlobalTheory_QRed_sub__8a2991d99594
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:22:20.488344+00:00
-- url     : https://prove2.me/submissions/da06a211-db85-4bc9-a011-e49de585284e

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlaceStatement
import Definitions.hex_cb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalInvariantIntegralsSymmetricHaarSubgroupsStatement
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralQuotientEqIntegralFactorQuotient
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_e8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceCmHostAdeles
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_04.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodGroupsReduceSplitPlaceFamilySucc
import Theorems.hex_7a.hex_24.Thm_GlobalTheory_QRed_hz_div_xi_ne
import Theorems.hex_71.hex_d5.Thm_P2M_GlobalTheory_QRed_loc__96b952a5f1f4
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_4d.hex_06.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_hs1
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_25.hex_ed.Thm_GlobalTheory_BesClosed_besGrp_isClosed
import Theorems.hex_b6.hex_a6.Thm_GlobalTheory_T_localInvariantIntegrals_symmetric_haarSubgroups
import Theorems.hex_33.hex_b9.Thm_GlobalTheory_T_periodLocalGroups_normalFrames_splitPlace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.QRed
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ} {S : Dbl2 ψ σ}
namespace GlobalTheory.QRed
theorem _root_.solution (Q : QStep S) : IsLocSub Q.q.v Q.gl₂ (besGrp S.B'.d S.B'.o) (R Q.k Q.n₂ (Q.c + 1) (σ + 1)) := by
  obtain ⟨h1, h2⟩ := (GlobalTheory.T.periodLocalGroups_normalFrames_splitPlace D Q.k Q.q Q.n₂ (Q.c + 1) σ).2 S.B' _ Q.F.F₂ Q.F.G₂ Q.gl₂
    (mul_ne_zero Q.F.s_ne (div_ne_zero_iff.1 (hz_div_xi_ne Q)).2) Q.F.bes' Q.loc₂
  refine ⟨GlobalTheory.BesClosed.besGrp_isClosed _ _ _ _ _ _ S.B'.d S.B'.o, h1, h2, fun s hs hs1 => ?_⟩
  exact ((GlobalTheory.T.localInvariantIntegrals_symmetric_haarSubgroups Q.k Q.ν Q.unitVol Q.n₂ (Q.c + 1) (σ + 1) Q.m₂ (GlobalTheory.SplitFlip.haarVol (KO _ _)) Q.haar₂
    GlobalTheory.SplitFlip.isHaarMeasure_haarVol_KO Q.vol₂).1 Q.F.jac.1 s hs hs1).1
end GlobalTheory.QRed
