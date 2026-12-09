-- Prove2me | Theorems.hex_2f.hex_bd.Thm_Formalism_MainNotions_Proposition5Numerics_notMem_sDegs_iff
-- name    : Formalism.MainNotions.Proposition5Numerics.notMem_sDegs_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:06:44.536702+00:00
-- url     : https://prove2.me/theorems/2fbd6ec5-7185-5638-a9c5-229a6b415bd1
-- title:
--   Proposition5 Numerics: not Mem s Degs iff
-- statement:
--   The Proposition5 Numerics construction uses the not Mem s Degs iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean#L24-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean#L24-L38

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

theorem Formalism.MainNotions.Proposition5Numerics.notMem_sDegs_iff (LL : Letters ι) (S : Set ι) (j : Fin n) (G : MvPolynomial (ι × Fin n) R) (k : ℤ) :
    k ∉ sDegs LL S j G ↔ FinalFormK k (twistSub LL S j G) := by sorry
