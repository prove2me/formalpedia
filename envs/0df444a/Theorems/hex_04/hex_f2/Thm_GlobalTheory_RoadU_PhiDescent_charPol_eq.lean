-- Prove2me | Theorems.hex_04.hex_f2.Thm_GlobalTheory_RoadU_PhiDescent_charPol_eq
-- name    : GlobalTheory.RoadU.PhiDescent.charPol_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T13:47:56.016973+00:00
-- url     : https://prove2.me/theorems/04f20bb7-9650-5419-9420-5ce5bec0718b
-- title:
--   Phi Descent: char Pol eq
-- statement:
--   The Phi Descent construction uses the char Pol eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusAllOfGood.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusAllOfGood.lean#L36-L43

import Mathlib
import Definitions.hex_55.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CyclicStrongAtCusp
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadLift
import Definitions.hex_e5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InfiniteQuadraticCMGoodBaseChangeSplitStatement
import Definitions.hex_3b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeaklyAttachedGaloisRepresentationBaseChangeRestStatement
import Definitions.hex_22.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PolarizedPairBaseChangePolarizedSameWeightStatement
import Definitions.hex_74.hex_72.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_RamificationIdxEqOneAndInertiaDegEqOne
import Definitions.hex_62.hex_11.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_BridgeJMemKwOfDecLe
import Definitions.hex_a0.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_DRSstCrysPstJumpsDescend
import Definitions.hex_24.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_WdRelOfFrobSS
import Definitions.hex_5c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_QuadraticTwists_ExBridge
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_a6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymmStatement
import Definitions.hex_67.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GamGalEqOfPlaceIso
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusAllOfGood
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalCut GlobalTheory.RoadU GlobalTheory.AboveL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.RoadU GlobalTheory.RoadU.PhiDescent

theorem GlobalTheory.RoadU.PhiDescent.charPol_eq {E Ω E' Ω' : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω'] [IsAlgClosure E' Ω']
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
    {A' : ValuationSubring Ω'} {w' : HeightOneSpectrum (𝓞 E')} {h' : IsPlaceOver A' w'}
    {φ : Ω ≃+* Ω'} {y : WD h} {y' : WD h'} (hy : WDRel φ y y') {σ : Weil h} {σ' : Weil h'} (hs : WeilRel φ σ σ') :
    y.charPol σ = y'.charPol σ' := by sorry
