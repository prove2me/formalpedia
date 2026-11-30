-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL.embT_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T10:58:25.248311+00:00
-- url     : https://prove2.me/submissions/9d548f7b-903c-426c-b19c-b185e9b835bd

import Mathlib
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Theorems.hex_4d.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_galE_sigmaOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
theorem _root_.solution : Function.Injective (embT D) := by
  intro τ τ' h
  have h2 : D.host.sigmaOf ((D.eTau τ : D.R.Psi) : D.R.GG) =
      D.host.sigmaOf ((D.eTau τ' : D.R.Psi) : D.R.GG) := by
    refine AlgEquiv.ext fun x => ?_
    exact D.host.φ₀.injective (congrArg (fun f : D.host.E →+* ℂ => f x) h)
  have h3 := congrArg (D.host.galE) h2
  rw [galE_sigmaOf, galE_sigmaOf] at h3
  exact D.eTau.injective (Subtype.ext h3)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.FL
