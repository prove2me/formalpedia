-- Prove2me | Theorems.hex_3d.hex_52.Thm_GlobalTheory_Proof_integralJets_normalisedThetaCombinations_away_d_tauEmb_eq
-- name    : GlobalTheory.Proof.integralJets_normalisedThetaCombinations_away_d.tauEmb_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:05:01.407009+00:00
-- url     : https://prove2.me/theorems/3d528f0c-1be4-5199-806c-43061d00626c
-- title:
--   integral Jets normalised Theta Combinations away d: tau Emb eq
-- statement:
--   The integral Jets normalised Theta Combinations away d construction uses the tau Emb eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralJetsNormalisedThetaCombinationsAwayD.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntegralJetsNormalisedThetaCombinationsAwayD.lean#L49-L55

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Definitions.hex_fb.hex_a4.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_HalfPeriodStandardCM
import Definitions.hex_0d.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_SelfDualComap
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_c5.hex_31.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Several
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_5b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaTranslatesAwayDiscStatement
import Definitions.hex_e9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PadicSeriesLinearCoordsEqFlatTaylorStatement
import Definitions.hex_83.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedThetaFamilyNormalisedAllPlacesStatement
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeJetsIntegralIffIntegralFramesStatement
import Definitions.hex_7f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralJetsNormalisedThetaCombinationsAwayD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H (cmL CmOK matH IsIsom taylorMv)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.integralJets_normalisedThetaCombinations_away_d

theorem GlobalTheory.Proof.integralJets_normalisedThetaCombinations_away_d.tauEmb_eq {D : D7} {p : ℕ} [Fact p.Prime] {lm : TaylorLogMetric.Qbar →+* ℂ_[p]} {ι : ℂ ≃+* ℂ_[p]}
    (hι : Formalism.L2.KerInert.IotaExt lm ι) (τ : D.what₂.Tau) (x : D.host.E) :
    TaylorLogMetric.tauEmb D lm τ x = ι (TaylorLogMetric.embT D τ x) := by sorry
