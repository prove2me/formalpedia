-- Prove2me | Theorems.hex_00.hex_11.Thm_GlobalTheory_ArchTens_Unfold_absLe_psi
-- name    : GlobalTheory.ArchTens.Unfold.absLe_psi
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:36:18.788649+00:00
-- url     : https://prove2.me/theorems/0011aac1-7867-51cf-bc41-502b1b2bf057
-- title:
--   Unfold: abs Le psi
-- statement:
--   The Unfold construction uses the abs Le psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L118-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DataBoundOfHalfFlip.lean#L118-L127

import Mathlib
import Definitions.hex_a2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceSzNonneg
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatIntegrandFlippedTensorLocallyConstantCompact
import Definitions.hex_f6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralUnfoldingVariablesMemFieldRange
import Definitions.hex_c1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicScalarBase
import Definitions.hex_af.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DataBoundOfHalfFlip
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.ArchTens GlobalTheory.ArchTens.Unfold
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj GlobalTheory.SumSize Formalism.BasicNotions
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ArchTens.Unfold.absLe_psi {D : D7} (σ : D.what₂.LL →+* ℂ) {ψ : AddChar k Circle} (hψ : HasConductor ψ 1) (a : k)
    (h : (ψ a : ℂ) ∈ Set.range D.what₂.embLL) : AbsLe σ (ψ (-a) : ℂ) 0 := by sorry
