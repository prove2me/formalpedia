-- Prove2me | solution 1 for GlobalTheory.ChainEquiv.rel_ioX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:00:13.98312+00:00
-- url     : https://prove2.me/submissions/29d3b958-b106-43ca-b133-b60ff07e412b

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_bb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKORatLeftAndEigenRight
import Definitions.hex_49.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarMapMulRightOfMemCompactSubgroup
import Definitions.hex_79.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FundamentalDomainSetIntegralMulRight
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Theorems.hex_5a.hex_42.Thm_GlobalTheory_ChainEquiv_step
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_ChainEquiv_range_left
import Theorems.hex_08.hex_7c.Thm_GlobalTheory_ChainEquiv_toMap_shift
import Theorems.hex_8f.hex_d7.Thm_GlobalTheory_ChainEquiv_meas_chain
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_37.hex_04.Thm_GlobalTheory_T_lastVector_lift_pair_flagLevel_characters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainEquiv
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks]
  [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
variable {R}
namespace GlobalTheory.ChainEquiv
theorem _root_.solution (hl : R.toLevCh.Is A.μ0) (hi : R.models_inf) (hY : R.models_νY) (hY' : R.models_νY') (hc : R.IsChain)
    (hX : R.models_νX) (hcX : R.models_cX) (hHX : R.models_HX)
    (hS : ∀ t j, j < D.R.m → SchurMult R.θ (R.MY j) (levS _ (R.βY j) (R.datYt t j R.triv))
      (levChi _ (R.βY j) (R.datYt t j R.triv)) (R.νY t j) (R.fdY t j))
    (t : T0) (g0 : G0 R.Pg D.R.r) (κ' : GA D D.sp.X') (hκ' : IsLevelLift D.sp.X' R.βX (R.datXt t) g0 κ') (y y' : (R.HX t).H)
    (hy : ∀ h, (R.HX t).e y' h = (levChi _ R.βX (flagL (R.datXt t)) κ')⁻¹ • (R.HX t).e y (h * (finHom _).rangeRestrict κ')) :
    Rel R t g0 (D.R.m - 1) (R.ioX t ((R.cX.toMap R.prX ∘ₗ (R.HX t).e).rangeRestrict y))
      (R.ioX t ((R.cX.toMap R.prX ∘ₗ (R.HX t).e).rangeRestrict y')) := by
  intro κ hκ v g
  have hm : D.R.m - 1 < D.R.m := by have := D.R.two_le_m; omega
  exact step R.ψ R.θ hi _ _ (R.ωX t) (hc.ωX t) _ _ _ _ (R.vX t) (hc.ptX t) (R.MY (D.R.m - 1))
      (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv) rfl _ (meas_chain hY hY' t _ hm).1 _ (meas_chain hY hY' t _ hm).2
      (hS t _ hm) R.ItX (hc.ItX t).ne _ (range_left R.cX R.prX (R.HX t) _ _ (hHX t).2.1) R.βX (R.datXt t) _
      (hX t).1.1 _ (hX t).2 (R.ioX t) (hc.ioX t) g0 κ hκ g0 κ' hκ' _
      (GlobalTheory.T.lastVector_lift_pair_flagLevel_characters R hl hi hc.ωX hc.vX t g0 κ κ' hκ hκ') _ _
      (toMap_shift R.cX hcX R.prX _ _ κ' hκ'.1 _ hy) v g
end GlobalTheory.ChainEquiv
