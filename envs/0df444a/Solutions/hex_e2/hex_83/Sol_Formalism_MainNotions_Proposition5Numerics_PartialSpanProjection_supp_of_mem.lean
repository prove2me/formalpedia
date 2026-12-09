-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.supp_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:51.897388+00:00
-- url     : https://prove2.me/submissions/2d3e775a-bdda-4d69-a80a-cf066a636583

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_f9.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ProjectionMemPartialSpan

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
open Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
variable {O : Type} [CommRing O] {σ : Type}
namespace Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
theorem _root_.solution {S : Set σ} {A : MvPolynomial σ O} (hA : A ∈ supported O S) {a : σ →₀ ℕ}
    (ha : a ∈ A.support) : ∀ v ∈ a.support, v ∈ S := by
  intro v hv
  exact (MvPolynomial.mem_supported.1 hA) ((MvPolynomial.mem_vars v).2 ⟨a, ha, hv⟩)
end Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
