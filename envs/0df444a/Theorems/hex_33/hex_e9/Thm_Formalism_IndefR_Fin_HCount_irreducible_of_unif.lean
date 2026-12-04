-- Prove2me | Theorems.hex_33.hex_e9.Thm_Formalism_IndefR_Fin_HCount_irreducible_of_unif
-- name    : Formalism.IndefR.Fin.HCount.irreducible_of_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:17:58.417975+00:00
-- url     : https://prove2.me/theorems/33e92cbd-536f-5930-a3f0-7abd46dc46ad
-- title:
--   HCount: irreducible of unif
-- statement:
--   The HCount construction uses the irreducible of unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L700-L746
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L700-L746

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
open IsDedekindDomain NumberField
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem Formalism.IndefR.Fin.HCount.irreducible_of_unif (x : ↥(Formalism.UG.Ov F v)) (hx : Formalism.UG.IsUnifV F v (x : v.adicCompletion F)) :
    Irreducible x := by sorry
