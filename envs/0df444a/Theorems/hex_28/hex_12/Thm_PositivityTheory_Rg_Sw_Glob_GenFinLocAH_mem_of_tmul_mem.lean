-- Prove2me | Theorems.hex_28.hex_12.Thm_PositivityTheory_Rg_Sw_Glob_GenFinLocAH_mem_of_tmul_mem
-- name    : PositivityTheory.Rg.Sw.Glob.GenFinLocAH.mem_of_tmul_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:35:05.862131+00:00
-- url     : https://prove2.me/theorems/2812b092-fdb3-5d90-a712-f5889bd10946
-- title:
--   Gen Fin Loc AH: mem of tmul mem
-- statement:
--   The Gen Fin Loc AH construction uses the mem of tmul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocE.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/GenFinLocE.lean#L63-L67

import Definitions.hex_de.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocD
import Definitions.hex_67.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GenFinLocE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open scoped TensorProduct
open IsDedekindDomain NumberField GlobalTheory.AdelicU Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GenFinLocAH
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.Rg.Sw.Glob.GenFinLocAH.mem_of_tmul_mem (v : HeightOneSpectrum (𝓞 F)) (a : Fv F v) (h : a ⊗ₜ[F] (1 : E) ∈ intLoc F E v) :
    a ∈ v.adicCompletionIntegers F := by sorry
