-- Prove2me | Theorems.hex_16.hex_6c.Thm_GlobalTheory_T_siegelUnipotent_inverse_entries_bounded
-- name    : GlobalTheory.T.siegelUnipotent_inverse_entries_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:28:47.006487+00:00
-- url     : https://prove2.me/theorems/166cf00f-4843-52b3-9743-c11b79a83679
-- title:
--   T: siegel Unipotent inverse entries bounded
-- statement:
--   The T construction uses the siegel Unipotent inverse entries bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelUnipotentInverseEntriesBoundedStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SiegelUnipotentInverseEntriesBoundedStatement.lean#L6-L7

import Mathlib
import Definitions.hex_22.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBounded
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBoundedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegelUnipotent_inverse_entries_bounded : ∀ n : ℕ, ∃ c : ℝ, ∀ u : Matrix (Fin n) (Fin n) ℝ, (∀ i, u i i = 1) → (∀ i j, j < i → u i j = 0) → (∀ i j, i < j → |u i j| ≤ 1 / 2) → ∃ v : Matrix (Fin n) (Fin n) ℝ, v * u = 1 ∧ u * v = 1 ∧ (∀ i j, j < i → v i j = 0) ∧ ∀ i j, |v i j| ≤ c := by sorry
