-- Prove2me | Theorems.hex_20.hex_4a.Thm_GlobalTheory_LocSW_Lin_actC_apply
-- name    : GlobalTheory.LocSW.Lin.actC_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:49:56.498204+00:00
-- url     : https://prove2.me/theorems/204aa3b8-3577-519b-8c1f-b1452e1f63b3
-- title:
--   Lin: act C apply
-- statement:
--   The Lin construction uses the act C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L123-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsLocallyConstantLinOm.lean#L123-L123

import Mathlib
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemKFinOfIsLocallyConstant
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_e3.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantLinOm
import Definitions.hex_96.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantLinOm
import Theorems.hex_27.hex_f2.Thm_GlobalTheory_HypPair_actC_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.WeilM MeasureTheory Matrix ValuativeRel Filter
open scoped Topology
open GlobalTheory GlobalTheory.LocSW GlobalTheory.LocSW.Lin
variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A] {c : A →ₐ[k] A} {δ : A} {β ν κ : Type} [Fintype β]
  [DecidableEq β] [Fintype ν] [DecidableEq ν] [Fintype κ] {JB : Matrix β β A} [Invertible (2 : k)]
omit [Fintype κ] [Invertible (2 : k)]

theorem GlobalTheory.LocSW.Lin.actC_apply (e : (β → A) ≃ₗ[k] (κ → k)) (g : GL β A) (u : β → A) : actC e g (e u) = e (g.val *ᵥ u) := by sorry
