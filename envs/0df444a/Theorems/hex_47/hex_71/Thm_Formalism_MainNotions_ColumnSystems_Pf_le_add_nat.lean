-- Prove2me | Theorems.hex_47.hex_71.Thm_Formalism_MainNotions_ColumnSystems_Pf_le_add_nat
-- name    : Formalism.MainNotions.ColumnSystems.Pf.le_add_nat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:50.526219+00:00
-- url     : https://prove2.me/theorems/47719b9e-2854-5d50-8035-483451d6da03
-- title:
--   Pf: le add nat
-- statement:
--   The Pf construction uses the le add nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/OtherEFree.lean#L17-L18

import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Definitions.hex_e3.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_OtherEFree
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
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero (KK O)] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.ColumnSystems.Pf.le_add_nat (x : WithTop ℤ) (b : ℕ) : x ≤ x + ((b : ℤ) : WithTop ℤ) := by sorry
