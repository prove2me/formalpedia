-- Prove2me | Theorems.hex_40.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_coeff_XD
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_coeff_XD
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:58.321433+00:00
-- url     : https://prove2.me/theorems/40fabed4-e028-53f0-b1b0-eeec1088c23e
-- title:
--   Standard Monomial Space: jone coeff XD
-- statement:
--   The Standard Monomial Space construction uses the jone coeff XD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2129-L2138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2129-L2138

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_coeff_XD (i : Fin N × Fin k) (p : MvPolynomial (Fin N × Fin k) Fd) (mm : Fin N × Fin k →₀ ℕ) :
    coeff mm (X i * pderiv i p) = (mm i : Fd) * coeff mm p := by sorry
