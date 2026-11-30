-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.mul_mem_annihilator_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:10:28.748508+00:00
-- url     : https://prove2.me/submissions/a2f8e57f-5f4a-4971-839b-e62546cb9ba9

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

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
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution : s * s' ∈ (F.ann s d).Ann :=
  Module.mem_annihilator.2 fun x => Subtype.ext (by
    have hx : s • x.1 = 0 := x.2
    show (s * s') • x.1 = 0
    rw [mul_comm, mul_smul, hx, smul_zero])
end Formalism.MainNotions.V.Pf.V2.Calc.E7
