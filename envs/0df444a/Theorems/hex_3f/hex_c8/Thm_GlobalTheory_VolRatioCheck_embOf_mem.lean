-- Prove2me | Theorems.hex_3f.hex_c8.Thm_GlobalTheory_VolRatioCheck_embOf_mem
-- name    : GlobalTheory.VolRatioCheck.embOf_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:20:53.048708+00:00
-- url     : https://prove2.me/theorems/3fc8b632-89ae-5333-91ae-89c8e0043d2f
-- title:
--   Vol Ratio Check: emb Of mem
-- statement:
--   The Vol Ratio Check construction uses the emb Of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/PlaceInjective.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/PlaceInjectivity/PlaceInjective.lean#L11-L13

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_7f.hex_56.Def_Development_AbelianVarietyTheory_Counterexamples_PlaceInjectivity_PlaceInjective
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField MeasureTheory
open GlobalTheory GlobalTheory.VolRatioCheck

theorem GlobalTheory.VolRatioCheck.embOf_mem (D : D7) (ρ : D.what₂.Tau) :
    embOf D ρ ∈ D.host.cmType := by sorry
