-- Prove2me | Theorems.hex_00.hex_71.Thm_Formalism_L2_SG_Saturated_sat_rel
-- name    : Formalism.L2.SG.Saturated.sat_rel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:43:57.666572+00:00
-- url     : https://prove2.me/theorems/007185ca-3e8e-5088-b2f7-eaf39caa0a7c
-- title:
--   Saturated: sat rel
-- statement:
--   The Saturated construction uses the sat rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L315-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L315-L317

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Saturated
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}
variable {P : LFlag S r T' → Prop}

theorem Formalism.L2.SG.Saturated.sat_rel {K : Type} [Field K] [Algebra K E] (hI : RelIso S r K) (hF : RelFun Λ F P K) :
    IsSat Λ F P {t | IsRel Λ F P K t} ∧ IsSat Λ F P {t | ¬ IsRel Λ F P K t} := by sorry
