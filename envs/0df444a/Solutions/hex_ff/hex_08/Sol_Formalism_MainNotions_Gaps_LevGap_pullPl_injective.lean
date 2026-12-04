-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.pullPl_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:12:29.750823+00:00
-- url     : https://prove2.me/submissions/80f5ba23-9bd6-439d-910d-825d31055833

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_4a.hex_5e.Thm_Formalism_MainNotions_Gaps_LevGap_exists_pullPl_eq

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
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution [IsGalois ℚ E] (p : ℕ) (hp : p.Prime)
    (hs : {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal}.ncard = Module.finrank ℚ E)
    (w : HeightOneSpectrum (𝓞 E)) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    Function.Injective (fun σ : E ≃ₐ[ℚ] E => pullPl σ w) := by
  let f : (E ≃ₐ[ℚ] E) → {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal} :=
    fun σ => ⟨pullPl σ w, (natCast_mem_pullPl σ w p).2 hw⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨w', hw'⟩
    obtain ⟨σ, hσ⟩ := exists_pullPl_eq p hp w w' hw hw'
    exact ⟨σ, Subtype.ext hσ⟩
  have hcard : Nat.card (E ≃ₐ[ℚ] E) ≤
      Nat.card {v : HeightOneSpectrum (𝓞 E) | (p : 𝓞 E) ∈ v.asIdeal} := by
    rw [Nat.card_coe_set_eq, hs, IsGalois.card_aut_eq_finrank]
  have hb := hsurj.bijective_of_nat_card_le hcard
  intro σ τ h
  exact hb.1 (Subtype.ext h)
end Formalism.MainNotions.Gaps.LevGap
