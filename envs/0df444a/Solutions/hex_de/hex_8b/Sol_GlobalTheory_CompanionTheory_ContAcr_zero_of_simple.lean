-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContAcr.zero_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:14:24.313702+00:00
-- url     : https://prove2.me/submissions/a21300b2-f6a8-4f17-9ebe-11a0eadf9587

import Mathlib
import Definitions.hex_68.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingBaseChangeFromUniversal
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Definitions.hex_7f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFunctionsPeriodRingSeparation
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContAcr
open TopologicalSpace
variable {R B X : Type} [CommRing R] [CommRing B] [TopologicalSpace X]
variable {j : B →+* R} {ev : X → R →+* B} {E : Clopens X → R}
namespace GlobalTheory.CompanionTheory.ContAcr
theorem _root_.solution [CompactSpace X] (hmul : ∀ V W, E (V ⊓ W) = E V * E W) (htop : E ⊤ = 1) (hbot : E ⊥ = 0)
    (hcompl : ∀ V, E V + E Vᶜ = 1) {x : R} (hx : Simple j ev E x) (h0 : ∀ z, ev z x = 0) : x = 0 := by
  have key : ∃ V : Clopens X, (Set.univ : Set X) ⊆ (V : Set X) ∧ E V * x = 0 := by
    refine isCompact_univ.induction_on (p := fun s => ∃ V : Clopens X, s ⊆ (V : Set X) ∧ E V * x = 0)
      ⟨⊥, Set.empty_subset _, by rw [hbot, zero_mul]⟩ ?_ ?_ ?_
    · rintro s t hst ⟨V, hV, h⟩
      exact ⟨V, hst.trans hV, h⟩
    · rintro s t ⟨V, hV, h⟩ ⟨W, hW, h'⟩
      refine ⟨V ⊔ W, Set.union_subset_union hV hW, ?_⟩
      have e : E (V ⊔ W) = E V + E W - E V * E W := by
        have h1 := hcompl (V ⊔ W)
        have h2 : (V ⊔ W)ᶜ = Vᶜ ⊓ Wᶜ := compl_sup
        rw [h2, hmul] at h1
        have h3 := hcompl V
        have h4 := hcompl W
        linear_combination h1 - (1 - E W) * h3 - E Vᶜ * h4
      rw [e]
      linear_combination (1 - E W) * h + h'
    · intro z _
      obtain ⟨V, hz, h⟩ := hx z
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (V.isOpen.mem_nhds hz), V, subset_rfl, ?_⟩
      rw [h, h0, map_zero, mul_zero]
  obtain ⟨V, hV, h⟩ := key
  have hT : V = ⊤ := SetLike.coe_injective (Set.eq_univ_of_univ_subset hV)
  rw [hT, htop, one_mul] at h
  exact h
end GlobalTheory.CompanionTheory.ContAcr
