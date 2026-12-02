-- Prove2me | Theorems.hex_0a.hex_11.Thm_Formalism_IndefR_flipTwoThree_weil_datum_unique_of_determinants
-- name    : Formalism.IndefR.flipTwoThree.weil_datum_unique_of_determinants
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:55:24.327274+00:00
-- url     : https://prove2.me/theorems/0a11bbed-209c-54e3-9cfb-33db913b6bdb
-- title:
--   flip Two Three: weil datum unique of determinants
-- statement:
--   The flip Two Three construction uses the weil datum unique of determinants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L183-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/WeilDatumUniqueOfDeterminants.lean#L183-L216

import Definitions.hex_c3.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteReal_InjectiveDecompositionAction
import Definitions.hex_dc.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilDatumUniqueOfDeterminants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis Formalism.IndefR.InjectiveDecompositionAction
  IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.flipTwoThree
variable {D : D7}

theorem Formalism.IndefR.flipTwoThree.weil_datum_unique_of_determinants (hD : DeterminantInUnitaryOne) (hR : RatDetP) (hSp : SplitDetP) : ConsequenceOfAdmissibleConstants := by sorry
