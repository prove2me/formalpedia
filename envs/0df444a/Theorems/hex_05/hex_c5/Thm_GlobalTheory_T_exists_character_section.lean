-- Prove2me | Theorems.hex_05.hex_c5.Thm_GlobalTheory_T_exists_character_section
-- name    : GlobalTheory.T.exists_character_section
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:40:15.150158+00:00
-- url     : https://prove2.me/theorems/05c5b53a-ef72-5636-8305-f89d8ff22953
-- title:
--   T: exists character section
-- statement:
--   The T construction uses the exists character section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCharacterSectionStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsCharacterSectionStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d4.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSection
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Theorems.hex_fc.hex_c8.Thm_GlobalTheory_CompanionTheory_Relay_exists_character_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_character_section : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (χ : T →* Rˣ), ∃ s : Γ(Γ.G.left, ⊤), Γ.HasValues s (fun t => ((χ t : Rˣ) : R)) := by sorry
