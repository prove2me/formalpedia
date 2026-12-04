-- Prove2me | Theorems.hex_12.hex_49.Thm_Formalism_IndefR_Fin_HCount_map_subtype_injective
-- name    : Formalism.IndefR.Fin.HCount.map_subtype_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:06.771954+00:00
-- url     : https://prove2.me/theorems/124982a0-df51-5939-ad16-30732985e0b7
-- title:
--   HCount: map subtype injective
-- statement:
--   The HCount construction uses the map subtype injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/ExistsSmulOfMapResidueEqZero.lean#L34-L35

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

theorem Formalism.IndefR.Fin.HCount.map_subtype_injective {m n : Type*} : Function.Injective (fun N : Matrix m n O => N.map O.subtype) := by sorry
