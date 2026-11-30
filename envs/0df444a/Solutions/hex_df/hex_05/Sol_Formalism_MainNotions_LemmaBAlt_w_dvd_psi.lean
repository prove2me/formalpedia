-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.w_dvd_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:22:28.781746+00:00
-- url     : https://prove2.me/submissions/8799d443-1099-45f9-b625-882d28e8e906

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Theorems.hex_47.hex_fc.Thm_Formalism_MainNotions_LemmaBAlt_p_dvd_of_cc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (S : UniformizedDVR p O) (s : ℤ) (x : WF p f) (h : WittVector.constantCoeff x = 0) :
    ∃ e : O, psiO p f O s x = S.w * e := by
  obtain ⟨y, rfl⟩ := p_dvd_of_cc p f x h
  have hp : S.w ∣ (p : O) := by
    have := S.p_mem
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer S.w).mp S.w_irr, Ideal.mem_span_singleton] at this
    exact this
  obtain ⟨t, ht⟩ := hp
  refine ⟨t * psiO p f O s y, ?_⟩
  rw [map_mul, map_natCast, ht, mul_assoc]
end Formalism.MainNotions.LemmaBAlt
