-- Prove2me | Theorems.hex_34.hex_6e.Thm_Formalism_MainNotions_LemmaBAlt_wedge_split_tan
-- name    : Formalism.MainNotions.LemmaBAlt.wedge_split_tan
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:17:47.77851+00:00
-- url     : https://prove2.me/theorems/346e406e-92fa-5382-b7a6-60040f5434a9
-- title:
--   Lemma BAlt: wedge split tan
-- statement:
--   The Lemma BAlt construction uses the wedge split tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L16-L23

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Definitions.hex_94.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_WedgeSplitTan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open B2
variable {r K : ℕ} {P : Type*} [CommRing P]

theorem Formalism.MainNotions.LemmaBAlt.wedge_split_tan (x : Fin (r + K) → P) (hx : ∀ a : Fin r, x (Fin.castAdd K a) = 0)
    (pl : Finset (Fin r) → P) (tn : Finset (Fin K) → P) (J : Finset (Fin (r + K))) :
    wedgeR x (fun J => pl (Jp J) * tn (Jt J)) J = pl (Jp J) * wedgeR (fun b => x (Fin.natAdd r b)) tn (Jt J) := by sorry
