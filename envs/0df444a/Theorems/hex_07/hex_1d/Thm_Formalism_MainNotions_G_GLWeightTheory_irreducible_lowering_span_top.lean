-- Prove2me | Theorems.hex_07.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_lowering_span_top
-- name    : Formalism.MainNotions.G.GLWeightTheory.irreducible_lowering_span_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:34:51.168539+00:00
-- url     : https://prove2.me/theorems/071db153-731c-48f5-bf7a-383749febeda
-- title:
--   GLWeight Theory: irreducible lowering span top
-- statement:
--   The GLWeight Theory construction uses the irreducible lowering span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean#L162-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IrreducibleStableContainsEqTop.lean#L162-L219

import Definitions.hex_d1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightLatticeOfFirstPart
import Definitions.hex_69.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.irreducible_lowering_span_top {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v) :
    Submodule.span (KK O) {x | ∃ u ∈ loweringOperatorMonoid E, x = u v} = ⊤ := by sorry
