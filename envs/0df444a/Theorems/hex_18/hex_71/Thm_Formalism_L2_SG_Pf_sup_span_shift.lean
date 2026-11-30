-- Prove2me | Theorems.hex_18.hex_71.Thm_Formalism_L2_SG_Pf_sup_span_shift
-- name    : Formalism.L2.SG.Pf.sup_span_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:40:44.87403+00:00
-- url     : https://prove2.me/theorems/18713a87-af85-5c46-9235-c9214a08cffa
-- title:
--   Pf: sup span shift
-- statement:
--   The Pf construction uses the sup span shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L869-L882
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L869-L882

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}

theorem Formalism.L2.SG.Pf.sup_span_shift {B : Submodule (𝓞 E) S.V} {v d : S.V} (hd : d ∈ B) :
    B ⊔ Submodule.span (𝓞 E) {v + d} = B ⊔ Submodule.span (𝓞 E) {v} := by sorry
