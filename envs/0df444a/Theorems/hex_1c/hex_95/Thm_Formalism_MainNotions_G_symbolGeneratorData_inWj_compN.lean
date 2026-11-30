-- Prove2me | Theorems.hex_1c.hex_95.Thm_Formalism_MainNotions_G_symbolGeneratorData_inWj_compN
-- name    : Formalism.MainNotions.G.symbolGeneratorData.inWj_compN
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:07.321482+00:00
-- url     : https://prove2.me/theorems/1c95dd67-cf1a-56cb-b5c6-09320a25367d
-- title:
--   symbol Generator Data: in Wj comp N
-- statement:
--   The symbol Generator Data construction uses the in Wj comp N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L88-L93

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

theorem Formalism.MainNotions.G.symbolGeneratorData.inWj_compN {w : O} (o : ℕ) {P : PP} {j : ℕ} (hP : InWj w P j) :
    InWj w (weightedHomogeneousComponent (normalVariableWeight n' k r) o P) j := by sorry
