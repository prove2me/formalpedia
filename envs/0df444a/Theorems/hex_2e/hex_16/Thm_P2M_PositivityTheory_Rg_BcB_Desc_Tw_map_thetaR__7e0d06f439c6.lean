-- Prove2me | Theorems.hex_2e.hex_16.Thm_P2M_PositivityTheory_Rg_BcB_Desc_Tw_map_thetaR__7e0d06f439c6
-- name    : P2M_PositivityTheory_Rg_BcB_Desc_Tw_map_thetaR__7e0d06f439c6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:45:09.351489+00:00
-- url     : https://prove2.me/theorems/2e169ff2-cd69-5e5d-8e4e-6eeaec056bac
-- title:
--   P2 M Positivity Theory Rg Bc B Desc Tw map theta R  7e0d06f439c6: P2 M Positivity Theory Rg Bc B Desc Tw map theta R  7e0d06f439c6
-- statement:
--   The P2 M Positivity Theory Rg Bc B Desc Tw map theta R  7e0d06f439c6 construction uses the P2 M Positivity Theory Rg Bc B Desc Tw map theta R  7e0d06f439c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/GlobalHarmonicExistence/InvolutionIntegrals/IntegralCompInvol.lean#L19-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/GlobalHarmonicExistence/InvolutionIntegrals/IntegralCompInvol.lean#L19-L27

import Mathlib
import Definitions.hex_dd.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsThetaInvolution
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_83.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_GlobalHarmonicExistence_InvolutionIntegrals_IntegralCompInvol
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc GlobalTheory.CompanionTheory.TwY
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.Tw
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_Desc_Tw_map_thetaR__7e0d06f439c6 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (σ : A →+* A) (τ : B →+* B)
    (h : ∀ x, f (σ x) = τ (f x)) (g : GL (Fin n) A) :
    GeneralLinearGroup.map f (thetaR σ n g) = thetaR τ n (GeneralLinearGroup.map f g) := by sorry

alias «PositivityTheory».«Rg».«BcB».«Desc».«Tw».«map_thetaR'» := P2M_PositivityTheory_Rg_BcB_Desc_Tw_map_thetaR__7e0d06f439c6
