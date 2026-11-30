-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockHorizDiv_intCast_not_mem_69cbd3301284
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:22:23.198632+00:00
-- url     : https://prove2.me/submissions/2b4d7790-888f-4026-ae93-6140ae08da06

import Mathlib
import Definitions.hex_c5.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCoeffCycle
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
import Definitions.hex_46.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockHorizDiv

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
theorem _root_.solution {ι : Fin 2 → Type} [∀ k, Fintype (ι k)] {Q : Ideal (MRing ι)} (hQ : IsHorizontal Q) {d : ℤ}
    (hd : d ≠ 0) : (d : MRing ι) ∉ Q := by
  intro h
  have : d ∈ Q.comap (C : ℤ →+* MRing ι) := by
    rw [Ideal.mem_comap, eq_intCast]
    exact h
  rw [hQ, Ideal.mem_bot] at this
  exact hd this
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockHorizDiv
