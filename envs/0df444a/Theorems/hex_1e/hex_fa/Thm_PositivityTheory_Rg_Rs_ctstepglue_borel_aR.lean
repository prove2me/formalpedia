-- Prove2me | Theorems.hex_1e.hex_fa.Thm_PositivityTheory_Rg_Rs_ctstepglue_borel_aR
-- name    : PositivityTheory.Rg.Rs.ctstepglue.borel_aR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:35:05.62896+00:00
-- url     : https://prove2.me/theorems/1efa07bf-ada7-5ff0-b344-c8a03a167a5d
-- title:
--   ctstepglue: borel a R
-- statement:
--   The ctstepglue construction uses the borel a R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L93-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L93-L112

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_45.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_ConjBlock
import Definitions.hex_e5.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_UnipGLMemAdelicBorel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ctstepglue
open PositivityTheory.Rg.Rs.An
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.ctstepglue.borel_aR {r : ℕ} {b : AdelicGLn.AdelicGL K n} (hb : b ∈ (adelicBorel (K := K) (n := n)))
    (t : ℝ) : ∃ X : UPos n r → 𝔸[K], b * aR K n r t = unipGL X * (aR K n r t * b) := by sorry
