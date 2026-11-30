-- Prove2me | Theorems.hex_3a.hex_8a.Thm_Formalism_MainNotions_RadialRuleConsequences_weight_eq
-- name    : Formalism.MainNotions.RadialRuleConsequences.weight_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:13:35.535841+00:00
-- url     : https://prove2.me/theorems/3a8a8b3f-2198-440c-9cb3-87605d0c5a81
-- title:
--   Radial Rule Consequences: weight eq
-- statement:
--   The Radial Rule Consequences construction uses the weight eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L179-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RadialLemmaE.lean#L179-L206

import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_f9.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FamilyBlockLiftEstimate
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Polynomial
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RadialRuleConsequences
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.LevR

theorem Formalism.MainNotions.RadialRuleConsequences.weight_eq (k0 r : ℕ) (T T' : ℝ) (x : Fin (r + 1) → ℂ) (hx : x ∈ OmX (r + 1))
    (hz : T * T' < Complex.normSq (zOf x)) :
    bcWeight (k0 + 1) r T T' (cOf x, zOf x) =
      (∏ a : Fin r, Complex.normSq (cOf x a))⁻¹ *
        ((∏ a : Fin r, ‖cOf x a‖ ^ (Mdim (k0 + 1) r a - 1)) *
          (Complex.normSq (zOf x) - T * T') ^ ((((k0 + 1 : ℕ) : ℝ) - 1) / 2)) ^ 2 := by sorry
