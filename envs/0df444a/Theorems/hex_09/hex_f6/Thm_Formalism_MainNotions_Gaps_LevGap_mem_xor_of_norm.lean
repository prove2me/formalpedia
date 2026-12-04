-- Prove2me | Theorems.hex_09.hex_f6.Thm_Formalism_MainNotions_Gaps_LevGap_mem_xor_of_norm
-- name    : Formalism.MainNotions.Gaps.LevGap.mem_xor_of_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:48.021922+00:00
-- url     : https://prove2.me/theorems/09f6c64d-7642-5a90-90c4-729cfe206fb3
-- title:
--   Lev Gap: mem xor of norm
-- statement:
--   The Lev Gap construction uses the mem xor of norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L522-L536
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L522-L536

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E] {F : Subfield E} [NumberField F]
  (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)

theorem Formalism.MainNotions.Gaps.LevGap.mem_xor_of_norm (p : ℕ) (pz : 𝓞 E) (hpz : (pz : E) * c (pz : E) = (p : E))
    (w : HeightOneSpectrum (𝓞 E)) (hw : (p : 𝓞 E) ∈ w.asIdeal) (hw2 : (p : 𝓞 E) ∉ w.asIdeal ^ 2) :
    (pz ∈ w.asIdeal ∧ pz ∉ (pullPl c w).asIdeal) ∨ (pz ∉ w.asIdeal ∧ pz ∈ (pullPl c w).asIdeal) := by sorry
