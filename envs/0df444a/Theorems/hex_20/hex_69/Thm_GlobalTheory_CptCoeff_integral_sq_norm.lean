-- Prove2me | Theorems.hex_20.hex_69.Thm_GlobalTheory_CptCoeff_integral_sq_norm
-- name    : GlobalTheory.CptCoeff.integral_sq_norm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:39.084874+00:00
-- url     : https://prove2.me/theorems/206963ca-16aa-53e4-a5a1-576085ad7195
-- title:
--   Cpt Coeff: integral sq norm
-- statement:
--   The Cpt Coeff construction uses the integral sq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelArchimedeanUnipotentSupport.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelArchimedeanUnipotentSupport.lean#L21-L28

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_81.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2Statement
import Definitions.hex_9f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelArchimedeanUnipotentSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.CptCoeff
open MeasureTheory Matrix ComplexConjugate

theorem GlobalTheory.CptCoeff.integral_sq_norm {X : Type} [MeasurableSpace X] {μ : Measure X} {h : X → ℂ} (hh : MemLp h 2 μ) :
    ∫ x, (((‖h x‖ ^ 2 : ℝ)) : ℂ) ∂μ = (((∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ).toReal : ℝ) : ℂ) := by sorry
