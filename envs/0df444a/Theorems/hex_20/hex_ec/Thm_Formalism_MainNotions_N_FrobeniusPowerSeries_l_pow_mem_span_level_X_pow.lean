-- Prove2me | Theorems.hex_20.hex_ec.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_l_pow_mem_span_level_X_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.l_pow_mem_span_level_X_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:59.062065+00:00
-- url     : https://prove2.me/theorems/20ec0e41-b0ad-5340-be7e-26f84538c62f
-- title:
--   Frobenius Power Series: l pow mem span level X pow
-- statement:
--   The Frobenius Power Series construction uses the l pow mem span level X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsUnitOfResidueConstNeZero.lean#L123-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsUnitOfResidueConstNeZero.lean#L123-L138

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_b9.hex_bf.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsUnitOfResidueConstNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.l_pow_mem_span_level_X_pow (P : PhiData O l) (s : ℕ) (hs : 1 ≤ s) (B : ℕ) :
    ∃ a b : O⟦X⟧, C (l : O) ^ B = a * P.p s + b * X ^ B := by sorry
