-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.zero_on_quo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:19:55.44372+00:00
-- url     : https://prove2.me/submissions/f20ab1f5-f006-4398-9425-0abedae4acbb

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule
import Theorems.hex_f2.hex_bb.Thm_Formalism_MainNotions_V_Pf_V2_Calc_E4_le_ann_quo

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
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution {𝔮 : Ideal R} {s : R} (hs : s ∈ 𝔮) (x : ((GMod.self 𝒜).quo 𝔮).M) : s • x = 0 :=
  Module.mem_annihilator.mp (le_ann_quo 𝒜 𝔮 hs) x
end Formalism.MainNotions.V.Pf.V2.Calc.E4
