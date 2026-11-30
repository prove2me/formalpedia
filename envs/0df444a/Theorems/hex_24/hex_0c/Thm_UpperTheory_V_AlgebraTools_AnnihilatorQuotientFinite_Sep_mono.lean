-- Prove2me | Theorems.hex_24.hex_0c.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_Sep_mono
-- name    : UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.Sep.mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:57.94026+00:00
-- url     : https://prove2.me/theorems/240ce2cb-a6de-404b-afba-d511f1955710
-- title:
--   Sep: mono
-- statement:
--   The Sep construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/SepIffInjective.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/HidaCompleteRings/SepIffInjective.lean#L9-L10

import Mathlib
import Definitions.hex_5f.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_SepIffInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
variable {O R K : Type*} [CommRing O] [CommRing R] [CommRing K] [Algebra O R] [Algebra O K]

theorem UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.Sep.mono {Y Y' : Set (R →ₐ[O] K)} (h : Sep Y) (hle : Y ⊆ Y') : Sep Y' := by sorry
