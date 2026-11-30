-- Prove2me | Theorems.hex_23.hex_8e.Thm_Formalism_MainNotions_N_Ln17_isAdicComplete_of_ideal_pow_le
-- name    : Formalism.MainNotions.N.Ln17.isAdicComplete_of_ideal_pow_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:41:30.198469+00:00
-- url     : https://prove2.me/theorems/238ee8b7-f5e5-5363-8b30-25f73d79b54a
-- title:
--   Ln17: is Adic Complete of ideal pow le
-- statement:
--   The Ln17 construction uses the is Adic Complete of ideal pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsAdicCompleteOfIdealPowLe.lean#L12-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsAdicCompleteOfIdealPowLe.lean#L12-L34

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_33.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsAdicCompleteOfIdealPowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup

theorem Formalism.MainNotions.N.Ln17.isAdicComplete_of_ideal_pow_le {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I J : Ideal R) [hJ : IsAdicComplete J M] (e : ℕ) (he : 1 ≤ e) (hJI : J ≤ I) (hIJ : I ^ e ≤ J) :
    IsAdicComplete I M := by sorry
