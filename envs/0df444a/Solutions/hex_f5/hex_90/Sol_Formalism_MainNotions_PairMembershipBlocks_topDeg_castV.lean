-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.topDeg_castV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:18:10.339518+00:00
-- url     : https://prove2.me/submissions/cfb4d03c-9dd7-4eac-8466-172fc3f61d8c

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Lemma5aGeneratorProducts
import Definitions.hex_9d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlanePairsOnBlocksAt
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem solution {n' m r K : ℕ} (hk : m + 1 = r + K) (b : Fin n' × Fin (r + K) →₀ ℕ) (t : Fin n') :
    topDeg (b.mapDomain (castV hk)) t = ∑ c, b (t, c) := by
  have hinj : Function.Injective (castV (n' := n') hk) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hv
    simp only [castV, Prod.mk.injEq, Fin.ext_iff, Fin.val_cast] at hv
    exact Prod.ext (Fin.ext hv.1) (Fin.ext hv.2)
  unfold topDeg
  refine ((finCongr hk.symm).sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finsupp.mapDomain_apply hinj b (t, c)

