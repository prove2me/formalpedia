-- Prove2me | Theorems.hex_35.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_isKStable_biTranslate_of_isKStable
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.isKStable_biTranslate_of_isKStable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:36:18.431993+00:00
-- url     : https://prove2.me/theorems/35d0a683-111d-5084-a831-5d1742891f89
-- title:
--   Cayley Indep A: is KStable bi Translate of is KStable
-- statement:
--   The Cayley Indep A construction uses the is KStable bi Translate of is KStable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/CayleyIndepA.lean#L132-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/CayleyIndepA.lean#L132-L135

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ₁ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {a b : Matrix (Fin n) (Fin n) ℂ}
  (hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ₁)
  (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ Formalism.REAL.Kset ε) (hb : b ∈ Formalism.REAL.Kset ε)
include ha hb

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.isKStable_biTranslate_of_isKStable {S : Submodule ℂ H} (h : Formalism.MainNotions.S.IsKStableOn ε σ₁ S) :
    Formalism.MainNotions.S.IsKStableOn ε (fun g => σ₁ (b * g * a)) S := by sorry
