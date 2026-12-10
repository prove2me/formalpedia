-- Prove2me | Theorems.hex_2b.hex_26.Thm_GlobalTheory_PolFan_eq_zero_of_linearIndependent_int_rat
-- name    : GlobalTheory.PolFan.eq_zero_of_linearIndependent_int_rat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T12:00:34.543052+00:00
-- url     : https://prove2.me/theorems/2b26ac3e-af55-51d4-8316-221e2847ca89
-- title:
--   Pol Fan: eq zero of linear Independent int rat
-- statement:
--   The Pol Fan construction uses the eq zero of linear Independent int rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfIsPartOfBasisBalFormsOfMem.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfIsPartOfBasisBalFormsOfMem.lean#L10-L36

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfIsPartOfBasisBalFormsOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.eq_zero_of_linearIndependent_int_rat {Y ι : Type} [Fintype ι] {f : ι → Y → ℤ}
    (hf : LinearIndependent ℤ f) (q : ι → ℚ) (hq : ∀ y, ∑ i, q i * (f i y : ℚ) = 0) : q = 0 := by sorry
