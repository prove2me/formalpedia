-- Prove2me | Theorems.hex_33.hex_17.Thm_Formalism_IndefR_Eqv_AdelDual_exists_nat_val_lt_one
-- name    : Formalism.IndefR.Eqv.AdelDual.exists_nat_val_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:18:55.717907+00:00
-- url     : https://prove2.me/theorems/3317e865-8e0b-5118-88a4-f148585bebba
-- title:
--   Adel Dual: exists nat val lt one
-- statement:
--   The Adel Dual construction uses the exists nat val lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/EqZeroOfMemFactorial.lean#L76-L84

import Mathlib
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.AdelDual
open Filter Topology
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]

theorem Formalism.IndefR.Eqv.AdelDual.exists_nat_val_lt_one (v : HeightOneSpectrum (𝓞 F)) :
    ∃ N : ℕ, 1 ≤ N ∧ Valued.v ((N : ℕ) : v.adicCompletion F) < 1 := by sorry
