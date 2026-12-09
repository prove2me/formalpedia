-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection.monomial_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:38:12.06128+00:00
-- url     : https://prove2.me/submissions/183b589f-099c-43f7-92e1-b093b2f9c188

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
theorem _root_.solution {S : Set σ} {a : σ →₀ ℕ} (c : O) (ha : ∀ v ∈ a.support, v ∈ S) :
    monomial a c ∈ supported O S := by
  rw [MvPolynomial.mem_supported]
  intro v hv
  obtain ⟨m, hm, hvm⟩ := (MvPolynomial.mem_vars v).1 hv
  have hma : m = a := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
  subst hma
  exact ha v hvm
end Formalism.MainNotions.Proposition5Numerics.PartialSpanProjection
