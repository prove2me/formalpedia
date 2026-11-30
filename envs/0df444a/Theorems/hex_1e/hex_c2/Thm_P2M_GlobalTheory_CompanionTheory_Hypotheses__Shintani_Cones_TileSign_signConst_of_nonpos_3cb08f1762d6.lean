-- Prove2me | Theorems.hex_1e.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonpos_3cb08f1762d6
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonpos_3cb08f1762d6
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:08:50.739813+00:00
-- url     : https://prove2.me/theorems/1ec2c853-5a4e-5928-b9c8-4ab1e48d2d47
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonpos 3cb08f1762d6: P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonpo
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonpos 3cb08f1762d6 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Cones Tile Sign sign Const of nonpos 3cb08f1762d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTilesSign.lean#L39-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SimplicialConeTilesSign.lean#L39-L62

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_31.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ComboNotMemSpan
import Definitions.hex_ac.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SimplicialConeTilesSign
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones.TileSign
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonpos_3cb08f1762d6 (l : V →ₗ[ℚ] ℚ) (s : Finset V) (h : ∀ v ∈ s, l v ≤ 0) : SignConst l (coneOn s) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Cones».«TileSign».«signConst_of_nonpos» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Cones_TileSign_signConst_of_nonpos_3cb08f1762d6
