-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.mem_Mu_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:17:24.23152+00:00
-- url     : https://prove2.me/submissions/19c57241-59e7-412c-915d-9105a13656aa

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (j : ℤ) (u : Fin r × Fin r → ℕ) (s : Set (ℤ × Fin r))
    (h : ∀ (a c : Fin r), (X.F.fr j a.val, c) ∈ s) : X.memMu O j u ∈ supported O s := by
  have hXm : ∀ v ∈ s, (MvPolynomial.X v : MvPolynomial (ℤ × Fin r) O) ∈ supported O s :=
    fun v hv => Algebra.subset_adjoin ⟨v, hv, rfl⟩
  unfold Dat.memMu
  exact Subalgebra.prod_mem _ fun v _ => Subalgebra.pow_mem _ (hXm _ (h v.1 v.2)) _
end Formalism.MainNotions.SelectionLemmas.Pf
