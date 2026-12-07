-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.one_lt_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:06.33924+00:00
-- url     : https://prove2.me/submissions/fd6d69f4-60d3-44e0-82af-b9f89f48be87

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_72.hex_d8.Thm_GroundTheory_Global_one_lt_absNorm_asIdeal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w W : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
  exact_mod_cast one_lt_absNorm_asIdeal v
end GlobalTheory.CompanionTheory.RatioBase
