-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_iv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:56.298895+00:00
-- url     : https://prove2.me/submissions/25616e97-eed6-435a-943b-3a3a7d63bdc7

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_dc.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NkExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (c Ah ρ u : ℝ) (hρ0 : 0 ≤ ρ) (hρc : ρ ≤ c) (hρA : ρ ≤ Ah) (hu0 : 0 ≤ u) :
    ρ * (c + Ah - u - ρ) ≤ c * Ah := by
  have hid : ρ * (c + Ah - u - ρ) = c * Ah - (c - ρ) * (Ah - ρ) - ρ * u := by ring
  rw [hid]
  have h1 : 0 ≤ (c - ρ) * (Ah - ρ) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ ρ * u := mul_nonneg hρ0 hu0
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
