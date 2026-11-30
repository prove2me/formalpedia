-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.scal_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:35:19.607699+00:00
-- url     : https://prove2.me/submissions/103490ad-c8ec-4e99-b8bc-25647ede2b8f

import Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
import Definitions.hex_52.hex_b0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdScal
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (ρ : E) (h : ∀ κ : E, κ + star κ = ρ * κ + star (ρ * κ)) : ρ = 1 := by
  have h1 := h (star (1 - ρ))
  have e1 : (1 - ρ) * star (1 - ρ) = star (1 - ρ) - ρ * star (1 - ρ) := by ring
  have h2 : (1 - ρ) * star (1 - ρ) + star ((1 - ρ) * star (1 - ρ)) = 0 := by
    have e2 : star ((1 - ρ) * star (1 - ρ)) = star (star (1 - ρ)) - star (ρ * star (1 - ρ)) := by
      rw [e1]
      exact star_sub _ _
    rw [e2, e1]
    linear_combination h1
  have h3 : star ((1 - ρ) * star (1 - ρ)) = (1 - ρ) * star (1 - ρ) := by
    rw [star_mul', star_star, mul_comm]
  rw [h3] at h2
  have h4 : (1 - ρ) * star (1 - ρ) = 0 := by
    have : (2 : E) * ((1 - ρ) * star (1 - ρ)) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have h5 : 1 - ρ = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · exact star_eq_zero.1 h
  exact (sub_eq_zero.1 h5).symm
end Formalism.MainNotions.BridgeLemma
