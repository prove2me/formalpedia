-- Prove2me | Theorems.hex_06.hex_ed.Thm_Formalism_L2_SG_Pf_hT_modX
-- name    : Formalism.L2.SG.Pf.hT_modX
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:57:21.720951+00:00
-- url     : https://prove2.me/theorems/06edc7e5-2208-550f-8823-be2012c04fd3
-- title:
--   Pf: h T mod X
-- statement:
--   The Pf construction uses the h T mod X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1049-L1057
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SaturatedPf.lean#L1049-L1057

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable (e f : Fin r → S.V)
variable {e f}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
include hee

theorem Formalism.L2.SG.Pf.hT_modX {y y' q q' : S.V} (hy : ∀ a, S.hT (e a) y = 0) (hy' : ∀ a, S.hT (e a) y' = 0)
    (hx : q - y ∈ Submodule.span E (Set.range e)) (hx' : q' - y' ∈ Submodule.span E (Set.range e)) :
    S.hT q q' = S.hT y y' := by sorry
