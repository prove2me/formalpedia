-- Prove2me | Theorems.hex_2f.hex_c7.Thm_Formalism_MainNotions_Proposition5Numerics_lowest_weight_C_nonpos
-- name    : Formalism.MainNotions.Proposition5Numerics.lowest_weight_C_nonpos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T19:33:56.297677+00:00
-- url     : https://prove2.me/theorems/2fc7c4cc-0232-5089-bb4e-14c1f558a1bc
-- title:
--   Proposition5 Numerics: lowest weight C nonpos
-- statement:
--   The Proposition5 Numerics construction uses the lowest weight C nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/LowestWeightCNonpos.lean#L69-L74

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {R : Type} [CommRing R] {ι : Type} {n : ℕ} [NeZero n]

theorem Formalism.MainNotions.Proposition5Numerics.lowest_weight_C_nonpos (LL : Letters ι) (S : Set ι) (c : R) :
    lam1S LL S (C c : MvPolynomial (ι × Fin n) R) ≤ 0 := by sorry
