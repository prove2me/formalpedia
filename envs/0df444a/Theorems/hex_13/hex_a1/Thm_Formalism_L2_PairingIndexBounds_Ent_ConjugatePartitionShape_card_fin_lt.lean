-- Prove2me | Theorems.hex_13.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Ent_ConjugatePartitionShape_card_fin_lt
-- name    : Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.card_fin_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:39:52.590107+00:00
-- url     : https://prove2.me/theorems/13a179bc-46ab-4ea0-bb89-4cbbd5c6bd44
-- title:
--   Conjugate Partition Shape: card fin lt
-- statement:
--   The Conjugate Partition Shape construction uses the card fin lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean#L49-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/ShapeEvenHolds.lean#L49-L59

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Mathlib
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS
open Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape

theorem Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.card_fin_lt (c m : ℕ) (hm : m ≤ c) : (Finset.univ.filter fun k : Fin c => k.val < m).card = m := by sorry
