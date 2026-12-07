-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RatioBase.good_rv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:31.103225+00:00
-- url     : https://prove2.me/submissions/b3a4cea6-fea6-4ab0-889b-c58aae884bcd

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_c0.hex_85.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_nonneg
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_le
import Theorems.hex_fc.hex_b1.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_unit
import Theorems.hex_ae.hex_fc.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_congr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution {e : HeightOneSpectrum (𝓞 F) → ℝ} (he : ∀ v, e v = 0 ∨ e v = 1 ∨ e v = -1) :
    Good fun v => rv v (e v) :=
  fun v => ⟨fun _ _ h => rv_congr _ h, fun _ h => rv_unit _ h, fun _ => rv_nonneg (he v) _, fun _ => rv_le (he v) _⟩
end GlobalTheory.CompanionTheory.RatioBase
