-- Prove2me | Theorems.hex_13.hex_5e.Thm_GlobalTheory_MixPer_Check_moveS
-- name    : GlobalTheory.MixPer.Check.moveS
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T20:50:28.724008+00:00
-- url     : https://prove2.me/theorems/135ebc1b-88d0-5d1f-a0e7-d68d9a0ab41b
-- title:
--   Check: move S
-- statement:
--   The Check construction uses the move S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L114-L116

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S S₀ T : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (n : GA D S) (β : Mx D S₀.rank ρ)
  (x : Mx D T.rank ρ)

theorem GlobalTheory.MixPer.Check.moveS (h2 : d.p0 ⬝ mt S n = d.p0 + β ⬝ d.pY) (w₀ : WO S₀ T) :
    d.ext0 T w₀ ⬝ mt S n = d.ext0 T w₀ + d.extY T (w₀ ⬝ β) := by sorry
