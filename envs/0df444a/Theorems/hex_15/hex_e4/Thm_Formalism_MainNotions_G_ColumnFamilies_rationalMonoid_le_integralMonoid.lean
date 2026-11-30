-- Prove2me | Theorems.hex_15.hex_e4.Thm_Formalism_MainNotions_G_ColumnFamilies_rationalMonoid_le_integralMonoid
-- name    : Formalism.MainNotions.G.ColumnFamilies.rationalMonoid_le_integralMonoid
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:26:44.000585+00:00
-- url     : https://prove2.me/theorems/15e47152-4805-59bc-9ee4-f4ba4bb0cd3b
-- title:
--   Column Families: rational Monoid le integral Monoid
-- statement:
--   The Column Families construction uses the rational Monoid le integral Monoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean#L114-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/NablaDualLatticeOfIrreducibleLowestGenerated.lean#L114-L125

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_7f.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_NablaDualLatticeOfIrreducibleLowestGenerated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ColumnFamilies.rationalMonoid_le_integralMonoid {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V) :
    Umon E ≤ UZmon E := by sorry
