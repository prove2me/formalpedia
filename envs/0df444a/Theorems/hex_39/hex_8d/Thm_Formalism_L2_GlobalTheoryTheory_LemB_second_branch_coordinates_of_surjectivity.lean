-- Prove2me | Theorems.hex_39.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_LemB_second_branch_coordinates_of_surjectivity
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.second_branch_coordinates_of_surjectivity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T20:45:27.125069+00:00
-- url     : https://prove2.me/theorems/398d87ea-fdc2-58fb-872c-7598c25abe51
-- title:
--   Lem B: second branch coordinates of surjectivity
-- statement:
--   The Lem B construction uses the second branch coordinates of surjectivity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchCoordinatesOfSurjectivity.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/SecondBranchCoordinatesOfSurjectivity.lean#L36-L42

import Definitions.hex_29.hex_a7.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchOfCoordinatesAndCount
import Definitions.hex_b2.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_ValuationDetBasisChangeZero
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_b5.hex_5f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchCoordinatesOfSurjectivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical

theorem Formalism.L2.GlobalTheoryTheory.LemB.second_branch_coordinates_of_surjectivity {D : D7} {u : D.what₂.Word} (h : OntoAll D u) : SecondBranchCoordinates D u := by sorry
