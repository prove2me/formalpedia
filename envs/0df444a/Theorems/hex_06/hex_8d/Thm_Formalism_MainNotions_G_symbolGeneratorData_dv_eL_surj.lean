-- Prove2me | Theorems.hex_06.hex_8d.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_surj
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_eL_surj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:59.587055+00:00
-- url     : https://prove2.me/theorems/068d566b-5cbf-592f-bb57-f4c2393c38ea
-- title:
--   symbol Generator Data: dv e L surj
-- statement:
--   The symbol Generator Data construction uses the dv e L surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L220-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L220-L223

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_eL_surj (j : ℤ) (x : ℤ) (hx : x ∈ F.letters j) : ∃ a, eL F j a = x := by sorry
