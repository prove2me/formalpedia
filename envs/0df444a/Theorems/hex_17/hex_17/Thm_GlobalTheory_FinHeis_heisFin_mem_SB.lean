-- Prove2me | Theorems.hex_17.hex_17.Thm_GlobalTheory_FinHeis_heisFin_mem_SB
-- name    : GlobalTheory.FinHeis.heisFin_mem_SB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:59:06.308819+00:00
-- url     : https://prove2.me/theorems/17178020-d138-58a3-aa42-bf1aad37e4d1
-- title:
--   Fin Heis: heis Fin mem SB
-- statement:
--   The Fin Heis construction uses the heis Fin mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergPreservesSchwartzBruhat.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergPreservesSchwartzBruhat.lean#L9-L17

import Mathlib
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.FinHeis
open GlobalTheory GlobalTheory.FinHeis

theorem GlobalTheory.FinHeis.heisFin_mem_SB : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (ψ : AddChar (AF F) ℂ),
    Continuous ψ → ∀ (a b : κ → Af F), ∀ g ∈ SB (κ → Af F), heisFin F ψ a b g ∈ SB (κ → Af F) := by sorry
