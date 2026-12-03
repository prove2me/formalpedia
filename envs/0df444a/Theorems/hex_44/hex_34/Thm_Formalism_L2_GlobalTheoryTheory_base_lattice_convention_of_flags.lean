-- Prove2me | Theorems.hex_44.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_base_lattice_convention_of_flags
-- name    : Formalism.L2.GlobalTheoryTheory.base_lattice_convention_of_flags
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:22.023153+00:00
-- url     : https://prove2.me/theorems/44342f1c-c35d-5406-89af-9b183000f63a
-- title:
--   Global Theory Theory: base lattice convention of flags
-- statement:
--   The Global Theory Theory construction uses the base lattice convention of flags property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfFlags.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BaseLatticeConventionOfFlags.lean#L39-L48

import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_6b.hex_56.Def_Formalism_LocalToGlobal_HermitianColumns_ClsNonempty
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.FrobeniusOrbits NumberField

theorem Formalism.L2.GlobalTheoryTheory.base_lattice_convention_of_flags {D : D7} (X : ErrX D) (hs : SeenDef D X) (u : D.what₂.Word)
    (h : AdmBRest D u (X.piT u)) : product_first_zeroth_parts.admB D u := by sorry
