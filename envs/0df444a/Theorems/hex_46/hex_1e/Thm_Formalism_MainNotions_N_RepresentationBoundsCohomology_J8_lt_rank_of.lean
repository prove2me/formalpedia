-- Prove2me | Theorems.hex_46.hex_1e.Thm_Formalism_MainNotions_N_RepresentationBoundsCohomology_J8_lt_rank_of
-- name    : Formalism.MainNotions.N.RepresentationBoundsCohomology.J8.lt_rank_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:06.198755+00:00
-- url     : https://prove2.me/theorems/461eb368-2265-5ce1-8f4f-72f7a2cdd8f6
-- title:
--   J8: lt rank of
-- statement:
--   The J8 construction uses the lt rank of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignOfAdmittedObjects.lean#L24-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignOfAdmittedObjects.lean#L24-L57

import Definitions.hex_b7.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingDataOfIdempotents
import Definitions.hex_c4.hex_ef.Def_Formalism_AdmissibleDesigns_DesignOfAdmittedObjects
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.RepresentationBoundsCohomology Formalism.MainNotions.N.RepresentationBoundsCohomology.J8
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.MainNotions.N
  Formalism.MainNotions.N.RepresentationBoundsCohomology

theorem Formalism.MainNotions.N.RepresentationBoundsCohomology.J8.lt_rank_of {K : Type} [Field K] {r t : ℕ} (M : Matrix (Fin (r + t)) (Fin (r + t)) K)
    (hc : ∀ c d : Fin t, M (Fin.natAdd r c) (Fin.natAdd r d) = if c = d then 1 else 0)
    (hcb : ∀ (c : Fin t) (b : Fin r), M (Fin.natAdd r c) (Fin.castAdd t b) = 0)
    (hac : ∀ (a : Fin r) (c : Fin t), M (Fin.castAdd t a) (Fin.natAdd r c) = 0)
    (a b : Fin r) (hab : M (Fin.castAdd t a) (Fin.castAdd t b) ≠ 0) : t + 1 ≤ M.rank := by sorry
