-- Prove2me | Theorems.hex_31.hex_ef.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_blkG_castAdd
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_castAdd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:18:28.092885+00:00
-- url     : https://prove2.me/theorems/31efcf48-d2d9-50c2-bfdf-1cd9b4086bbf
-- title:
--   Representation Bounds Cohomology: blk G cast Add
-- statement:
--   The Representation Bounds Cohomology construction uses the blk G cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L16-L17

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_a6.hex_f8.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEqOfProdEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open Matrix Polynomial Formalism.RepresentationBoundsCohomology.ringDataObjects
variable (r t : ℕ)

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.blkG_castAdd (a : Fin r) : blkG r t (Fin.castAdd t a) = 0 := by sorry
