-- Prove2me | Theorems.hex_2f.hex_45.Thm_Formalism_MainNotions_InvariantsGenerators_InvariantsFromGenerators_mem_H0Lat
-- name    : Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.mem_H0Lat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:14:20.850121+00:00
-- url     : https://prove2.me/theorems/2f45982e-7c73-4efa-8f53-9b06f9453475
-- title:
--   Invariants From Generators: mem H0 Lat
-- statement:
--   The Invariants From Generators construction uses the mem H0 Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantsIsoOfGenerators.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/InvariantsIsoOfGenerators.lean#L38-L44

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_HerrClassFieldOfNorms
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
variable (S : Sit)
variable {S}

theorem Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators.mem_H0Lat {T : LocLat S.G S.Qp S.LL S.O} (t : ↥T.L.T) : t ∈ invariantLattice T ↔ ∀ g, T.actT g t = t := by sorry
