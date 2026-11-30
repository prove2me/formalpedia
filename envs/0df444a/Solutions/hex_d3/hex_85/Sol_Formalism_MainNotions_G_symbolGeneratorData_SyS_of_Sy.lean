-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.SyS_of_Sy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:07:42.394262+00:00
-- url     : https://prove2.me/submissions/2cd7ffb5-a9d9-4d13-a1f6-05c72208fcf4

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
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {o : ℕ} {P : PP} (h : Sy w Fr Q g o P) : P ∈ SyS w Fr Q g := AddSubmonoid.subset_closure ⟨o, h⟩
end Formalism.MainNotions.G.symbolGeneratorData
