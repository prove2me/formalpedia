-- Prove2me | Theorems.hex_32.hex_cc.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_xflag_mono
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.xflag_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:30:56.02966+00:00
-- url     : https://prove2.me/theorems/32cc2b77-d3ea-4ae4-bb49-53cbe0a56ddc
-- title:
--   Relative Index Flags: xflag mono
-- statement:
--   The Relative Index Flags construction uses the xflag mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L87-L90

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_dd.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_HTSpanLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelativeIndexFlags
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E}
variable (Λ : Submodule (𝓞 E) S.V)
variable {Λ}
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.xflag_mono {T : E} (F : LFlag S r T) (j : ℕ) : Xflag F j ≤ Xflag F (j + 1) := by sorry
