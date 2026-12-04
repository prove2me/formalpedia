-- Prove2me | Theorems.hex_34.hex_82.Thm_GlobalTheory_CompanionTheory_WittIwasawa_exists_unitary_commuting
-- name    : GlobalTheory.CompanionTheory.WittIwasawa.exists_unitary_commuting
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:19:54.128213+00:00
-- url     : https://prove2.me/theorems/34827be5-38d0-57cb-af67-d06897f4620d
-- title:
--   Witt Iwasawa: exists unitary commuting
-- statement:
--   The Witt Iwasawa construction uses the exists unitary commuting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L121-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitaryCommuting.lean#L121-L143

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

theorem GlobalTheory.CompanionTheory.WittIwasawa.exists_unitary_commuting {n r : ℕ} (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian)
    (hT2 : T * T = 1) (A A' : Matrix (Fin n) (Fin r) ℂ) (h1 : Aᴴ * A = A'ᴴ * A')
    (h2 : Aᴴ * (T * A) = A'ᴴ * (T * A')) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, Uᴴ * U = 1 ∧ U * T = T * U ∧ U * A = A' := by sorry
