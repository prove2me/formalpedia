-- Prove2me | Theorems.hex_11.hex_56.Thm_GlobalTheory_LeviOrb_quotInt_eq_zero_of_sub
-- name    : GlobalTheory.LeviOrb.quotInt_eq_zero_of_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:08:26.63866+00:00
-- url     : https://prove2.me/theorems/11562ddc-81f4-59e6-b114-bbc2b685ca8e
-- title:
--   Levi Orb: quot Int eq zero of sub
-- statement:
--   The Levi Orb construction uses the quot Int eq zero of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticTraceFromModel.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticTraceFromModel.lean#L60-L65

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_b6.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ParabolicLeviDecomposition
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_f9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralizerRegularLeviCommutativeNoncompactStatement
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeHypothesisFormsAgreeStatement
import Definitions.hex_74.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviMonotoneInParabolicStatement
import Definitions.hex_6c.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TruncationCoefficientsInvariantStatement
import Definitions.hex_56.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularCentralizerNoncompactStatement
import Definitions.hex_04.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishingStatement
import Definitions.hex_14.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingProjectionStatement
import Definitions.hex_48.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticTraceFromModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.LeviOrb
variable {H : Type} [Group H] [MeasurableSpace H] {T : Subgroup H} {dt : Measure T} {dh : Measure H}

theorem GlobalTheory.LeviOrb.quotInt_eq_zero_of_sub {F G : H → ℂ} (hF : Integrable (GlobalTheory.AutomorphicL2Unitary.descend T F) (quotMeas T dt dh))
    (hG : HasQuotInt T dt dh G 0) (hS : quotInt T dt dh (fun x => F x - G x) = 0) : quotInt T dt dh F = 0 := by sorry
