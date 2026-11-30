-- Prove2me | Theorems.hex_22.hex_6b.Thm_PositivityTheory_UnitarySelfGeneration_GF_trunc_mul
-- name    : PositivityTheory.UnitarySelfGeneration.GF.trunc_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:21:24.221807+00:00
-- url     : https://prove2.me/theorems/226b9a14-162d-4a05-b3a3-952c9f8d738a
-- title:
--   GF: trunc mul
-- statement:
--   The GF construction uses the trunc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagLU.lean#L49-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LGenflagLU.lean#L49-L71

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_b7.hex_e9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LGenflagLU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar Matrix
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.GF
variable {r : ℕ}
variable {R R' : Type} [CommRing R] [CommRing R']

theorem PositivityTheory.UnitarySelfGeneration.GF.trunc_mul (k : Fin r) (A C : Matrix (Fin r) (Fin r) R) (hC : Up C) :
    trunc k (A * C) = trunc k A * trunc k C := by sorry
