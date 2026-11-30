-- Prove2me | Theorems.hex_04.hex_a6.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_diag_conj
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.diag_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:32:17.508178+00:00
-- url     : https://prove2.me/theorems/04a645a5-a33d-5011-8697-617603013a40
-- title:
--   Representation Bounds Cohomology: diag conj
-- statement:
--   The Representation Bounds Cohomology construction uses the diag conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L85-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEqOfProdEq.lean#L85-L101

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
variable {r t : ℕ} {A : Type} [CommRing A]

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.diag_conj (M : Matrix (Fin (r + t)) (Fin (r + t)) A)
    (hM : ∀ a b, blkG r t a ≠ blkG r t b → M a b = 0) :
    (Matrix.diagonal fun a => if blkG r t a = 0 then (0 : A) else 1) * M *
        (Matrix.diagonal fun a => if blkG r t a = 0 then (0 : A) else 1) =
      Matrix.diagonal fun a => if blkG r t a = 0 then 0 else M a a := by sorry
