-- Prove2me | Theorems.hex_0a.hex_46.Thm_GlobalTheory_RealTheta_bar_algebraMap
-- name    : GlobalTheory.RealTheta.bar_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:13:38.33719+00:00
-- url     : https://prove2.me/theorems/0a46c1b6-db14-576d-96e9-b356735dc7d0
-- title:
--   Real Theta: bar algebra Map
-- statement:
--   The Real Theta construction uses the bar algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantTraceGeneratorLocal.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantTraceGeneratorLocal.lean#L12-L21

import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_e1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantTraceGeneratorLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
open GlobalTheory GlobalTheory.RealTheta
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.RealTheta.bar_algebraMap (H : Host E) (r : 𝓞 (maximalRealSubfield E)) :
    H.bar (algebraMap _ (𝓞 E) r) = algebraMap _ (𝓞 E) r := by sorry
