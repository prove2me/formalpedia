-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.isHomSub_of_comp_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:09:17.896183+00:00
-- url     : https://prove2.me/submissions/c3ad3f06-4e96-4692-aef3-6b7347317c1f

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  (𝒜 : Deg k → Submodule B R) (F : GMod B R k) [Decomposition F.gr]
variable [GradedAlgebra 𝒜]
omit [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution {N : Submodule R F.M}
    (hN : ∀ x ∈ N, ∀ m, (decompose F.gr x m : F.M) ∈ N) : F.IsHomSub N := by
  classical
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 (fun x hx => hx.1))
  rw [← DirectSum.sum_support_decompose F.gr x]
  exact Submodule.sum_mem _ (fun m _ =>
    Submodule.subset_span ⟨hN x hx m, m, (decompose F.gr x m).2⟩)
end Formalism.MainNotions.V.Pf.V2.Calc
