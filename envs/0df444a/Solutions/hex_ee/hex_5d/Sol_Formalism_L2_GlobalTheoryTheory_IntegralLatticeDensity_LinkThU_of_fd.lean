-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.LinkThU_of_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:16.88224+00:00
-- url     : https://prove2.me/submissions/bc26eb21-46fe-41d5-a7d3-89cba73a131d

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_1f.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_normSq_U_of_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution
    (hfd : ∀ D : D7, ∀ cc : Ideal (𝓞 D.host.K), IsCurveIdeal D cc → ∀ δ : ℂ, IsDiscriminantTwelfthRootOfIdealLattice D cc δ →
      ∀ N N' L L', admitted D N N' L L' →
        Countable (La D (tor0 D cc δ) (N := N) (N' := N') L L') ∧
        ∃ Fd : Set (VC D N N'), IsAddFundamentalDomain (La D (tor0 D cc δ) L L') Fd volume) :
    LinkThU := by
  intro D cc hcc δ hδ N N' L L' hA G hG x
  obtain ⟨hc, hfd'⟩ := hfd D cc hcc δ hδ N N' L L' hA
  haveI := hc
  exact normSq_U_of_fd (tor0 D cc δ) _ hfd' G hG x
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
