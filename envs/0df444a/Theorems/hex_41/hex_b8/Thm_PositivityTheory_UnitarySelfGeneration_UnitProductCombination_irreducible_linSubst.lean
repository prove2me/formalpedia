-- Prove2me | Theorems.hex_41.hex_b8.Thm_PositivityTheory_UnitarySelfGeneration_UnitProductCombination_irreducible_linSubst
-- name    : PositivityTheory.UnitarySelfGeneration.UnitProductCombination.irreducible_linSubst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:28:00.757292+00:00
-- url     : https://prove2.me/theorems/41b87f74-9c27-5777-a1b3-e0446446148c
-- title:
--   Unit Product Combination: irreducible lin Subst
-- statement:
--   The Unit Product Combination construction uses the irreducible lin Subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TotalDegreeLinSubstLe.lean#L68-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TotalDegreeLinSubstLe.lean#L68-L133

import Mathlib
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_2b.hex_78.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TotalDegreeLinSubstLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt

theorem PositivityTheory.UnitarySelfGeneration.UnitProductCombination.irreducible_linSubst {K : Type} [Field K] {B N n : ℕ} {M : Matrix (Fin N) (Fin n) K}
    {P : Matrix (Fin n) (Fin N) K} (h : M * P = 1) {f : MvPolynomial (Fin B × Fin N) K} (hf : Irreducible f) :
    Irreducible (linSubst M f) := by sorry
