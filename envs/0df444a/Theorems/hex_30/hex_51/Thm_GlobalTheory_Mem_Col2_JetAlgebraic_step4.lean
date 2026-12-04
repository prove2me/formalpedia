-- Prove2me | Theorems.hex_30.hex_51.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_step4
-- name    : GlobalTheory.Mem.Col2.JetAlgebraic.step4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:12:18.441915+00:00
-- url     : https://prove2.me/theorems/30511d6f-abd1-5c0f-a753-33f146928f5b
-- title:
--   Jet Algebraic: step4
-- statement:
--   The Jet Algebraic construction uses the step4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VacuumEntireAndNormalizedJetsAlgebraic.lean#L94-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/VacuumEntireAndNormalizedJetsAlgebraic.lean#L94-L116

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_dd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilOThZeroTriv
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefInTranslate
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_8a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslates
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficient
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetAlgebraic
open Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThetaAlgebraic Formalism.L2.Th1.H
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type}
variable {S : Set (V → ℂ)} {v : ι → V}
variable {n : Type} [Fintype n]

theorem GlobalTheory.Mem.Col2.JetAlgebraic.step4 (f : Fin 4 → (n → ℂ) → ℂ) (hf : ∀ a, Differentiable ℂ (f a))
    (h : Gen (Subtype.val : AV (Fin 4 × n) → _) fun z => ∏ a, f a (sl a z)) (a : Fin 4) (u : AV n) :
    Gen (Subtype.val : AV (Fin 4 × n) → _) fun z => ∏ b, Function.update f a (fun y => fderiv ℂ (f a) y u.1) b (sl b z) := by sorry
