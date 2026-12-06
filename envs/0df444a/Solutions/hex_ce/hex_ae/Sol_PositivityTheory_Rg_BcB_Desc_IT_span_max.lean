-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.Desc.IT.span_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:23:20.870726+00:00
-- url     : https://prove2.me/submissions/8f6b507f-4f47-4a46-bdfb-7d898abf7610

import Definitions.hex_7d.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RSplitCore2
import Definitions.hex_eb.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_LyingOverPrimes_InertThin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Desc PositivityTheory.Rg.BcB.Desc.IT
variable {K : Type} [Field K] [NumberField K]
namespace PositivityTheory.Rg.BcB.Desc.IT
theorem _root_.solution {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsMaximal := by
  haveI := Fact.mk hp
  exact Int.ideal_span_isMaximal_of_prime p
end PositivityTheory.Rg.BcB.Desc.IT
