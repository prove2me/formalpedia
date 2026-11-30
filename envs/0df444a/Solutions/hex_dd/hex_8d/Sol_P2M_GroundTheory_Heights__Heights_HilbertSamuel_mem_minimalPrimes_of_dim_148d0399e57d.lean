-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_minimalPrimes_of_dim_148d0399e57d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:57:05.487055+00:00
-- url     : https://prove2.me/submissions/5d5580d4-9f29-4849-b664-a05cb67baf9f

import Mathlib
import Definitions.hex_a4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsModulePieceHilbert
import Definitions.hex_0b.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbertChain
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_a6.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PModulePieceHilbert
import Theorems.hex_25.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_dim_add_one_le_of_lt_9919cb5308c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {J₂ q : Ideal (MRing ι)} {d : ℕ} (hq : q.IsPrime) (hrel : IsRelevant q)
    (hJq : J₂ ≤ q)
    (hdim : ∀ W : Ideal (MRing ι), W.IsPrime → J₂ ≤ W → IsRelevant W →
      ringKrullDim (MRing ι ⧸ W) ≤ ((d + Fintype.card K : ℕ) : WithBot ℕ∞))
    (hqd : ringKrullDim (MRing ι ⧸ q) = ((d + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    q ∈ J₂.minimalPrimes := by
  obtain ⟨W, hW, hWq⟩ := Ideal.exists_minimalPrimes_le hJq
  rcases eq_or_lt_of_le hWq with h | h
  · exact h ▸ hW
  · exfalso
    have := hW.1.1
    have hWrel : IsRelevant W := fun k => by
      obtain ⟨i, hi⟩ := hrel k
      exact ⟨i, fun h' => hi (hWq h')⟩
    have h1 := dim_add_one_le_of_lt h
    have h2 := hdim W hW.1.1 hW.1.2 hWrel
    rw [hqd] at h1
    have h3 := h1.trans h2
    have h' : (((d + Fintype.card K + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
        (((d + Fintype.card K : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      exact_mod_cast h3
    have : d + Fintype.card K + 1 ≤ d + Fintype.card K := by exact_mod_cast h'
    omega
end GroundTheory.Heights₂.Heights.HilbertSamuel
