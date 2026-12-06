-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries.isEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:55.329587+00:00
-- url     : https://prove2.me/submissions/1e166450-65c1-4fc1-9bda-7bc9342956c4

import Definitions.hex_fd.hex_bd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SatIndepOf
import Definitions.hex_f3.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BaseChangeWeyl_ContinuousRingHom
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Topology WithZero
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemB
open PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))
namespace PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries
theorem _root_.solution : (ValuativeRel.valuation (w.adicCompletion E)).IsEquiv Valued.v :=
  ValuativeRel.isEquiv _ _
end PositivityTheory.Rg.BcB.F.LemB.ConjugationUpperEntries
