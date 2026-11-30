-- Prove2me | Theorems.hex_01.hex_be.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_nlam_mul
-- name    : Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:36:36.430352+00:00
-- url     : https://prove2.me/theorems/01be82f6-0d1e-5975-8a02-df039260bca0
-- title:
--   Relative Index Flags: nlam mul
-- statement:
--   The Relative Index Flags construction uses the nlam mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RelativeIndexFlags/HTSpanLeft.lean#L122-L125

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

theorem Formalism.L2.SG.Pf.RelativeIndexFlags.nlam_mul {T : E} {F : LFlag S r T} {a b : S.V ≃ₗ[E] S.V} (ha : a ∈ NLam Λ F)
    (hb : b ∈ NLam Λ F) : a * b ∈ NLam Λ F := by sorry
