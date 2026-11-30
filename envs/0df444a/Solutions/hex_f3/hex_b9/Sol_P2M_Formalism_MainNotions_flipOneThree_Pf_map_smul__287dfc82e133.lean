-- Prove2me | solution 1 for P2M_Formalism_MainNotions_flipOneThree_Pf_map_smul__287dfc82e133
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:49:49.255752+00:00
-- url     : https://prove2.me/submissions/c5d919f8-0b13-4777-87a0-de4cbe6998da

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {σ : Type*} (c : A) (f : MvPolynomial σ A) : map φ (c • f) = φ c • map φ f := by
  rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
end Formalism.MainNotions.flipOneThree.Pf
