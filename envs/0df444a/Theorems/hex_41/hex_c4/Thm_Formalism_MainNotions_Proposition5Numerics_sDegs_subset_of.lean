-- Prove2me | Theorems.hex_41.hex_c4.Thm_Formalism_MainNotions_Proposition5Numerics_sDegs_subset_of
-- name    : Formalism.MainNotions.Proposition5Numerics.sDegs_subset_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:46:47.753506+00:00
-- url     : https://prove2.me/theorems/41c4f39c-b212-5c4d-b272-a5c58533ff22
-- title:
--   Proposition5 Numerics: s Degs subset of
-- statement:
--   The Proposition5 Numerics construction uses the s Degs subset of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean#L40-L45

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.sDegs_subset_of {ι' : Type*} (LL : Letters ι) (S : Set ι) (LL' : Letters ι') (S' : Set ι') (j : Fin n)
    (G : MvPolynomial (ι × Fin n) R) (F : MvPolynomial (ι' × Fin n) R)
    (h : ∀ k, FinalFormK k (twistSub LL' S' j F) → FinalFormK k (twistSub LL S j G)) : sDegs LL S j G ⊆ sDegs LL' S' j F := by sorry
