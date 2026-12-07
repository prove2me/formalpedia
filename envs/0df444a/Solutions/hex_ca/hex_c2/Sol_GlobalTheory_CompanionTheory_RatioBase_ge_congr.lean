-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.ge_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:26.107649+00:00
-- url     : https://prove2.me/submissions/17448f0c-d154-4cbc-a488-f30c2db2f3f0

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_f2.hex_68.Thm_GlobalTheory_CompanionTheory_RatioBase_ge_iff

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
namespace GlobalTheory.CompanionTheory.RatioBase
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {i : ℕ} {s s' : Fv F v} (h : Valued.v s = Valued.v s') :
    Ge v i s ↔ Ge v i s' := by
  rw [ge_iff, ge_iff, h]
  have : s ≠ 0 ↔ s' ≠ 0 := by
    rw [← (Valued.v : Valuation (Fv F v) _).ne_zero_iff, ← (Valued.v : Valuation (Fv F v) _).ne_zero_iff (x := s'), h]
  rw [this]
end GlobalTheory.CompanionTheory.RatioBase
