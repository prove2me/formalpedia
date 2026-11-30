-- Prove2me | Theorems.hex_3f.hex_c9.Thm_Formalism_MainNotions_G_ColumnFamilies_contragredient_span_highestWeight_eq_top
-- name    : Formalism.MainNotions.G.ColumnFamilies.contragredient_span_highestWeight_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:30:30.395132+00:00
-- url     : https://prove2.me/theorems/3fc90404-bcad-5af5-b749-2023ee6d63d4
-- title:
--   Column Families: contragredient span highest Weight eq top
-- statement:
--   The Column Families construction uses the contragredient span highest Weight eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/HighestWeightSpaceEqSpanHighestWeightVector.lean#L261-L327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/HighestWeightSpaceEqSpanHighestWeightVector.lean#L261-L327

import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_82.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_HighestWeightSpaceEqSpanHighestWeightVector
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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
variable {n : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.ColumnFamilies.contragredient_span_highestWeight_eq_top (D : Formalism.BasicNotions.D7) [CharZero (KK O)] {E : GLOps n (KK O) V} {mu : Fin n → ℤ} {v : V}
    {v' : Module.Dual (KK O) V} (hI : IsIrrHW E mu v) (hv0 : v' ≠ 0) :
    Submodule.span (KK O) {x | ∃ u ∈ Umon (dualOps E), x = u v'} = ⊤ := by sorry
