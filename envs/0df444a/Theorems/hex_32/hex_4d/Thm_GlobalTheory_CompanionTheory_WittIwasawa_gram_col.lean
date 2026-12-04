-- Prove2me | Theorems.hex_32.hex_4d.Thm_GlobalTheory_CompanionTheory_WittIwasawa_gram_col
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.gram_col
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:38.83456+00:00
-- url     : https://prove2.me/theorems/324d0703-fdba-576b-b377-41e1b90c6c85
-- title:
--   Witt Iwasawa: gram col
-- statement:
--   The Witt Iwasawa construction uses the gram col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L106-L108

import Mathlib
import Definitions.hex_b5.hex_da.Def_GroundTheory_AutomorphicForms_RealGroupsIwasawa
import Definitions.hex_08.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLoc
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WittIwasawa
variable {n : ℕ} {κ : Type*}

theorem GlobalTheory.CompanionTheory.WittIwasawa.gram_col {κ' : Type*} (A : Matrix (Fin n) κ ℂ) (B : Matrix (Fin n) κ' ℂ) (a : κ) (b : κ') :
    (Aᴴ * B) a b = ⟪col A a, col B b⟫_ℂ := by sorry
