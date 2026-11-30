-- Prove2me | Theorems.hex_0d.hex_70.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_tile_inside_5b84166da765
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_tile_inside_5b84166da765
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:37.130103+00:00
-- url     : https://prove2.me/theorems/0d707e19-f912-5e0f-ade2-5de40bee873a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles tile inside 5b84166da765: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles tile inside 5b84166da765
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles tile inside 5b84166da765 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Sign Tiles tile inside 5b84166da765 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTiling.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTiling.lean#L32-L39

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_7d.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSignStatement
import Definitions.hex_49.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTiling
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.SignTiles
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_tile_inside_5b84166da765 {P : Set V} {Q : Set V → Prop} {C : Set V} (h : Tile P Q C) :
    Tile P (fun A => Q A ∧ A ⊆ C) C := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«SignTiles».«tile_inside» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_SignTiles_tile_inside_5b84166da765
