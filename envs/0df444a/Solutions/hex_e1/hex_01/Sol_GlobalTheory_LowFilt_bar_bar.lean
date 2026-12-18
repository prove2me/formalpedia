-- Prove2me | solution 1 for GlobalTheory.LowFilt.bar_bar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:54:42.266339+00:00
-- url     : https://prove2.me/submissions/de01f3e2-3cb6-4994-9e48-6ac4e985b338

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_f8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletion
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LowFilt
open GlobalTheory.LowDat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
namespace GlobalTheory.LowFilt
theorem _root_.solution (H : Host E) (a : 𝓞 E) : H.bar (H.bar a) = a := H.starRing.star_involutive a
end GlobalTheory.LowFilt
