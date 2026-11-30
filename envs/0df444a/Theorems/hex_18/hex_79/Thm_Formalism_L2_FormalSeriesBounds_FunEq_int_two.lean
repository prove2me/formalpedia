-- Prove2me | Theorems.hex_18.hex_79.Thm_Formalism_L2_FormalSeriesBounds_FunEq_int_two
-- name    : Formalism.L2.FormalSeriesBounds.FunEq.int_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:58.794143+00:00
-- url     : https://prove2.me/theorems/18791d9d-cc3b-5ef9-a709-3c0d9a3f7862
-- title:
--   Fun Eq: int two
-- statement:
--   The Fun Eq construction uses the int two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivTripleMultiplicationMaximal.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivTripleMultiplicationMaximal.lean#L47-L51

import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.FunEq.int_two {w : Pt C 3 dd} (P : Pt C 3 dd) (hP : ∀ j, IntS V (P j)) (hw : ∀ j, IntS V (w j)) :
    ∀ k j, IntS V ((![P, w] : Fin 2 → Pt C 3 dd) k j) := by sorry
