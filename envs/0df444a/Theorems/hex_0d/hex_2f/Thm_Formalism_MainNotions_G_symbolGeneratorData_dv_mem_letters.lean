-- Prove2me | Theorems.hex_0d.hex_2f.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_mem_letters
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_mem_letters
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:33:51.077055+00:00
-- url     : https://prove2.me/theorems/0d2f0d9d-b17f-4fd3-ac98-3f113cfef311
-- title:
--   symbol Generator Data: dv mem letters
-- statement:
--   The symbol Generator Data construction uses the dv mem letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L299-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L299-L301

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
variable {F} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_mem_letters (j y : ℤ) : y ∈ F.letters j ↔ (F.fr (j - 1) 0 ≤ y ∧ y ≤ F.fr j (r - 1)) ∧ posOf n' y ∈ F.TT := by sorry
