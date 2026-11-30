-- Prove2me | Theorems.hex_3a.hex_9e.Thm_GlobalTheory_Alc_hw_line_field
-- name    : GlobalTheory.Alc.hw_line_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:09:40.167403+00:00
-- url     : https://prove2.me/theorems/3a9eaf77-9cfa-5842-8605-c0233dd01fbb
-- title:
--   Alc: hw line field
-- statement:
--   The Alc construction uses the hw line field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DualWeylHighestWeightSpaceLineField.lean#L62-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DualWeylHighestWeightSpaceLineField.lean#L62-L81

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualWeylEqEvalAtOneSmulExtremalOfRowWeight
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
import Definitions.hex_2c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualWeylHighestWeightSpaceLineField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.hw_line_field : ∀ (k : Type) [Field k] (N : ℕ) (ν : Fin N → ℕ), Antitone ν → ∀ f ∈ dualWeyl k N N ν,
    IsWeightedHomogeneous (rowW N N) f ν → ∃ c : k, f = c • hw k le_rfl ν := by sorry
