-- Prove2me | Theorems.hex_10.hex_f6.Thm_Formalism_L2_SG_Saturated_not_BBneP_of_generic
-- name    : Formalism.L2.SG.Saturated.not_BBneP_of_generic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:26:12.22222+00:00
-- url     : https://prove2.me/theorems/10f6bf1f-0a89-43b1-bfcd-df7396b42f43
-- title:
--   Saturated: not BBne P of generic
-- statement:
--   The Saturated construction uses the not BBne P of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L181-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/Saturated.lean#L181-L187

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

theorem Formalism.L2.SG.Saturated.not_BBneP_of_generic {g : ℕ} {F' : LFlag S r T'} (h : IsGeneric Λ g F F')
    (P : HeightOneSpectrum (𝓞 E)) : ¬ BBneP Λ g F F' P := by sorry
