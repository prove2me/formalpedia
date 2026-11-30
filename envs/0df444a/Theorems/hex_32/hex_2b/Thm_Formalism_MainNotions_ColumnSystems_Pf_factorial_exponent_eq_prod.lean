-- Prove2me | Theorems.hex_32.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_factorial_exponent_eq_prod
-- name    : Formalism.MainNotions.ColumnSystems.Pf.factorial_exponent_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:20.455675+00:00
-- url     : https://prove2.me/theorems/322b6d40-017d-5e83-ac98-b2b128c19a59
-- title:
--   Pf: factorial exponent eq prod
-- statement:
--   The Pf construction uses the factorial exponent eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/FactorialExponentEqProd.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/FactorialExponentEqProd.lean#L45-L47

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_b9.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FactorialExponentEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.factorial_exponent_eq_prod {ι : Type} [Fintype ι] {k : ℕ} (μ : ι × Fin k →₀ ℕ) :
    expFact μ = ∏ x : ι, ∏ c : Fin k, (μ (x, c)).factorial := by sorry
