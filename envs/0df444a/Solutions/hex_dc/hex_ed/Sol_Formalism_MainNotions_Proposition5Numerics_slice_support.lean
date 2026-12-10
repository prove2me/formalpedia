-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.slice_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:09.527026+00:00
-- url     : https://prove2.me/submissions/7ea6121b-9a82-41bd-9edc-34a917a6538e

import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial
import Definitions.hex_e3.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwistSliceCoeff
import Theorems.hex_82.hex_1c.Thm_Formalism_MainNotions_Proposition5Numerics_mem_support_sum_monomial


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
open Formalism.MainNotions.G
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} (T : Set ι) (F : MvPolynomial (ι × Fin n) R)
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (M mo' : ι × Fin n →₀ ℕ) (h : mo' ∈ (sliceT T F M).support) :
    ∃ mo ∈ F.support, offT T mo = M ∧ onT T mo = mo' := by
  obtain ⟨mo, hmo, rfl⟩ := mem_support_sum_monomial _ _ _ _ h
  exact ⟨mo, (Finset.mem_filter.1 hmo).1, (Finset.mem_filter.1 hmo).2, rfl⟩
end Formalism.MainNotions.Proposition5Numerics
