-- Prove2me | Theorems.hex_1c.hex_ef.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_card_blk
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.card_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:32:45.159176+00:00
-- url     : https://prove2.me/theorems/1cef8b9b-8f09-533a-aeb9-afa8f42bf40c
-- title:
--   Representation Bounds Cohomology: card blk
-- statement:
--   The Representation Bounds Cohomology construction uses the card blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DistinctEigenvalueCornerPerturbationOfBlocks.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DistinctEigenvalueCornerPerturbationOfBlocks.lean#L15-L34

import Definitions.hex_3b.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_GoodCongruenceDataOf
import Definitions.hex_1e.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_DistinctEigenvalueCornerPerturbationOfBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i)))
  (ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))) (π : N.X i)

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.card_blk (r t : ℕ) (c : Fin (t + 1)) (hc : c ≠ 0) :
    Fintype.card {a : Fin (r + t) // blkG r t a = c} = 1 := by sorry
