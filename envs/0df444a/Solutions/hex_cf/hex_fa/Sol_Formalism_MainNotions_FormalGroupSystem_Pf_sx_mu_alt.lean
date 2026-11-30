-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_mu_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:30:55.89796+00:00
-- url     : https://prove2.me/submissions/246b9612-56af-495f-84b6-48ccc37ac583

import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
import Theorems.hex_c0.hex_e3.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_mu_alt_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF altF)
open Formalism.InvariantFactorPaths.G7.LogarithmEquivalence (altR)
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (vp : K') (hvp : vp ^ (p ^ 2 - 1) = (p : K')) (μ : PowerSeries K')
    (h0 : PowerSeries.constantCoeff μ = 0)
    (h1 : (PowerSeries.subst μ (lamF p vp) : PowerSeries K') = PowerSeries.X) (n : ℕ) :
    ∃ y ∈ Rp p K' vp, PowerSeries.coeff n μ - PowerSeries.coeff n (altF K' p) = (p : K') * y := by
  obtain ⟨y, hy⟩ := sx_mu_alt_int p K' vp hvp μ h0 h1 n
  exact ⟨(y : K'), intCast_mem _ y, hy⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
