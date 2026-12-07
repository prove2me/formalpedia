-- Prove2me | Theorems.hex_05.hex_05.Thm_GlobalTheory_MixPer_Check_psiUni_two
-- name    : GlobalTheory.MixPer.Check.psiUni_two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T20:50:21.707686+00:00
-- url     : https://prove2.me/theorems/05052004-48a1-5d38-a91b-e66bb93bc00d
-- title:
--   Check: psi Uni two
-- statement:
--   The Check construction uses the psi Uni two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L182-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/SymplecticAdjointInclusionZero.lean#L182-L185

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

theorem GlobalTheory.MixPer.Check.psiUni_two (ψ : AddChar (AF D.host.F) ℂ) (t : AF D.host.F) : ∃ u ∈ UX D 2, psiUni ψ u = ψ t := by sorry
