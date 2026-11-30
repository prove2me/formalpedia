-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRational_proof_c7312c906609
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:59:01.982134+00:00
-- url     : https://prove2.me/submissions/8a57468b-9a93-4c86-8498-a91855167deb

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Theorems.hex_d8.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636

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
open NmSectionsRationalProof
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace NmSectionsRational
theorem _root_.solution (h : KH.SecEqStatement) : NmSectionsRational.Statement := by
  intro K _ ι _ Ω _ _ y a ha hy hbir hnorm
  obtain ⟨τ₀, hτ₀⟩ := h K ι Ω y a ha hy
  refine ⟨τ₀, fun τ hτ s hs => ?_⟩
  classical
  have hchart : ∀ c : ∀ k, ι k, ∃ m : ℕ, 1 ≤ m ∧ ((∀ k, y ⟨k, c k⟩ ≠ 0) →
      (m : Ω) * (s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * (a k : ℤ)))) ∈ chartRingZ y c) := by
    intro c
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨m, hm, hmem⟩ := exists_nat_mul_mem_chartRingZ y hbir hnorm c hc (hs c hc)
      exact ⟨m, hm, fun _ => hmem⟩
    · exact ⟨1, le_rfl, fun h' => absurd h' hc⟩
  choose m hm1 hm using hchart
  refine ⟨∏ c, m c, Nat.one_le_iff_ne_zero.mpr (Finset.prod_pos fun c _ => hm1 c).ne', ?_⟩
  rw [← hτ₀ τ hτ]
  intro c hc
  have hsplit : (∏ c', m c' : ℕ) = (∏ c' ∈ Finset.univ.erase c, m c') * m c :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ c)).symm
  have hval : ((∏ c', m c' : ℕ) : Ω) * s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * (a k : ℤ))) =
      ((∏ c' ∈ Finset.univ.erase c, m c' : ℕ) : Ω) *
        ((m c : Ω) * (s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * (a k : ℤ))))) := by
    rw [hsplit]; push_cast; ring
  rw [hval]
  exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _) (hm c hc)
end NmSectionsRational
end GroundTheory.Heights₂.Heights.HilbertSamuel
