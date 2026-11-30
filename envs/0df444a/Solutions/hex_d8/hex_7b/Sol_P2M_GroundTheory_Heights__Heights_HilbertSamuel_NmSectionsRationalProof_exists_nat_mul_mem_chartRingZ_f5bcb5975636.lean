-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_chartRingZ_f5bcb5975636
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:27.54641+00:00
-- url     : https://prove2.me/submissions/56427716-a96b-4ba6-b6b4-1d2b6df436cd

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Theorems.hex_d5.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_chartRingZ_le_0f2b2aefed57
import Theorems.hex_f5.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_isFractionRing_chart_a3c9bdebc8a8
import Theorems.hex_20.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_adjoin_int_7e10e0821ae9
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
theorem _root_.solution [CharZero Ω] (y : (Σ k, ι k) → Ω) (hbir : Birational y)
    (hnorm : KH.NormalGenericFibre y) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ integralClosure (chartRingZ y c) Ω) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : Ω) * x ∈ chartRingZ y c := by
  set A := Algebra.adjoin ℚ (Set.range fun p : Σ k, ι k => y p / y ⟨p.1, c p.1⟩)
  have := isFractionRing_chart y hbir c hc
  have : IsIntegrallyClosed A := hnorm c hc
  let φ : chartRingZ y c →+* A := (Subring.inclusion fun z hz => chartRingZ_le y c hz :
    (chartRingZ y c).toSubring →+* A.toSubring)
  have hxA : IsIntegral A x :=
    IsIntegral.map_of_comp_eq φ (RingHom.id Ω) (by ext; rfl) (hx : IsIntegral _ x)
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (K := Ω)).mp hxA
  have hxm : x ∈ A := hz ▸ z.2
  exact exists_nat_mul_mem_adjoin_int hxm
end GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
