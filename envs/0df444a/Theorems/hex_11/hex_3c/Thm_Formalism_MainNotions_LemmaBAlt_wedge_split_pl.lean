-- Prove2me | Theorems.hex_11.hex_3c.Thm_Formalism_MainNotions_LemmaBAlt_wedge_split_pl
-- name    : Formalism.MainNotions.LemmaBAlt.wedge_split_pl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:23:23.899715+00:00
-- url     : https://prove2.me/theorems/113cf7d3-468c-4b48-b43c-60b960a36091
-- title:
--   Lemma BAlt: wedge split pl
-- statement:
--   The Lemma BAlt construction uses the wedge split pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/WedgeSplitTan.lean#L34-L45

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

theorem Formalism.MainNotions.LemmaBAlt.wedge_split_pl (x : Fin (r + K) → P) (hx : ∀ b : Fin K, x (Fin.natAdd r b) = 0)
    (pl : Finset (Fin r) → P) (tn : Finset (Fin K) → P) (htn : ∀ J'', J'' ≠ ∅ → tn J'' = 0)
    (J : Finset (Fin (r + K))) :
    wedgeR x (fun J => pl (Jp J) * tn (Jt J)) J = wedgeR (fun a => x (Fin.castAdd K a)) pl (Jp J) * tn (Jt J) := by sorry
