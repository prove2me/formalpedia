-- Prove2me | Theorems.hex_04.hex_5b.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_plnm_det
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_plnm_det
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:10.225378+00:00
-- url     : https://prove2.me/theorems/045b861b-7cc6-55c5-8849-aec6bb206f8c
-- title:
--   symbol Generator Data: dv plnm det
-- statement:
--   The symbol Generator Data construction uses the dv plnm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L378-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L378-L385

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
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}
variable {O : Type} [CommRing O] {K : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_plnm_det (j : ℤ) (A : Fin r → Fin (Mj F j)) :
    plnm F j O K (rename (plVar (K := K)) (letterDeterminant O A)) =
      (Matrix.of fun l b : Fin r => (X (eL F j (A l), Fin.castAdd K b) : SegRing O r K)).det := by sorry
