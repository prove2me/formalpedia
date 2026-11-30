-- Prove2me | Theorems.hex_09.hex_58.Thm_GlobalTheory_T_pow_one_series_p_formula
-- name    : GlobalTheory.T.pow_one_series_p_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:36:40.584374+00:00
-- url     : https://prove2.me/theorems/09588393-d072-5036-8b6d-910b10bb82a7
-- title:
--   T: pow one series p formula
-- statement:
--   The T construction uses the pow one series p formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowOneSeriesPFormulaStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowOneSeriesPFormulaStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormula
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_b9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOneSeriesPFormulaStatement
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_one_series_p_formula : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), ∃ g : PS R 2 d, AxOne g ∧ pow1 B p = ev (n := 2) ![ptPow R d p 0, pt R d 1] g ∧ bil g 1 1 = am B p := by sorry
