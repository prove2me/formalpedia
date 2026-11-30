-- Prove2me | Theorems.hex_1c.hex_95.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_closed_24e617361677
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_closed_24e617361677
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:55.85457+00:00
-- url     : https://prove2.me/theorems/1c959815-c4e7-5891-9b30-5b92a88040b7
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family closed 24e617361677: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family closed 24e617361677
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family closed 24e617361677 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones tile family closed 24e617361677 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniConeDecomposition.lean#L101-L105

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_bb.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniConeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_closed_24e617361677 : ∀ {F : Type} [Field F] [NumberField F] (P : Set F) (Q : Set F → Prop) (C : Set F), Tile P Q C → (0 : F) ∉ C →
    ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (v : ∀ c, Fin (r c) → F), (∀ c, 0 < r c) ∧
      (∀ c, LinearIndependent ℚ (v c)) ∧ (∀ c i, v c i ∈ P) ∧ (∀ c, openCone (v c) ⊆ C) ∧
      ∀ x ∈ C, ∃! c, x ∈ openCone (v c) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«tile_family_closed» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_tile_family_closed_24e617361677
