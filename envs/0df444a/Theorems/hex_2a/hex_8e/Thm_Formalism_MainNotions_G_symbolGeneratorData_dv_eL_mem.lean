-- Prove2me | Theorems.hex_2a.hex_8e.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_eL_mem
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_eL_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:32:43.632187+00:00
-- url     : https://prove2.me/theorems/2a8efae7-abc3-4b52-b73e-cc46b14969a7
-- title:
--   symbol Generator Data: dv e L mem
-- statement:
--   The symbol Generator Data construction uses the dv e L mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L218-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L218-L218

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

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_eL_mem (j : ℤ) (a : Fin (Mj F j)) : eL F j a ∈ F.letters j := by sorry
