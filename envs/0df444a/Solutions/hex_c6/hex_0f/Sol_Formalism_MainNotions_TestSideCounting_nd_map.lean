-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.nd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:20:20.748119+00:00
-- url     : https://prove2.me/submissions/50dc8c5a-48be-4b83-94fc-3d655889a26b

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul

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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {R' : Type} [CommRing R'] (f : R →+* R') {r T : ℕ} {P : MvPolynomial (TV n' k) R}
    (hP : P ∈ NDsub R n' k r T) : map f P ∈ NDsub R' n' k r T := by
  rw [NDsub, MvPolynomial.mem_restrictSupport_iff] at hP ⊢
  exact fun m hm => hP (MvPolynomial.support_map_subset f P hm)
end Formalism.MainNotions.TestSideCounting
