-- Prove2me | Theorems.hex_3d.hex_8f.Thm_GlobalTheory_CompanionTheory_Domination_isMaximal_of_comap
-- name    : GlobalTheory.CompanionTheory.Domination.isMaximal_of_comap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:19:29.779124+00:00
-- url     : https://prove2.me/theorems/3d8fb11f-6fac-4012-abe7-f3149d4c118d
-- title:
--   Domination: is Maximal of comap
-- statement:
--   The Domination construction uses the is Maximal of comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMax.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalSubringIntegralClosureMax.lean#L17-L24

import Mathlib
import Definitions.hex_bf.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalSubringIntegralClosureMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Domination

theorem GlobalTheory.CompanionTheory.Domination.isMaximal_of_comap {K : Type} [Field K] (R T : Subring K) (hRT : R ≤ T)
    (hint : ∀ t ∈ T, IsIntegral R t) (P : Ideal T) [P.IsPrime]
    (hc : (P.comap (Subring.inclusion hRT)).IsMaximal) : P.IsMaximal := by sorry
