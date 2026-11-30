-- Prove2me | Theorems.hex_43.hex_81.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_prod
-- name    : Formalism.MainNotions.G.symbolGeneratorData.SyS_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:02:36.29816+00:00
-- url     : https://prove2.me/theorems/438101ed-af4f-5526-9067-a7495da8967f
-- title:
--   symbol Generator Data: Sy S prod
-- statement:
--   The symbol Generator Data construction uses the Sy S prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L57-L63

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable {w Fr Q g}

theorem Formalism.MainNotions.G.symbolGeneratorData.SyS_prod {κ : Type*} (s : Finset κ) (f : κ → PP) (h : ∀ t ∈ s, f t ∈ SyS w Fr Q g) :
    ∏ t ∈ s, f t ∈ SyS w Fr Q g := by sorry
