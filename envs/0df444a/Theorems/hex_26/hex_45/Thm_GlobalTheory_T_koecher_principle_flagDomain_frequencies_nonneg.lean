-- Prove2me | Theorems.hex_26.hex_45.Thm_GlobalTheory_T_koecher_principle_flagDomain_frequencies_nonneg
-- name    : GlobalTheory.T.koecher_principle_flagDomain_frequencies_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T00:43:42.150482+00:00
-- url     : https://prove2.me/theorems/2645ecfd-867e-5aec-8c95-91b9bd20b46f
-- title:
--   T: koecher principle flag Domain frequencies nonneg
-- statement:
--   The T construction uses the koecher principle flag Domain frequencies nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KoecherPrincipleFlagDomainFrequenciesNonnegStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KoecherPrincipleFlagDomainFrequenciesNonnegStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonneg
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_b9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KoecherPrincipleFlagDomainFrequenciesNonnegStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.koecher_principle_flagDomain_frequencies_nonneg : OrbitThickSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (P : Frame X.Ψ r → ℂ), 1 < Module.finrank ℚ E / 2 → X.IsSec la P → ThickBdd X (X.pnorm la P) → FreqNonneg X la P := by sorry
