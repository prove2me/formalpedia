-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries.tv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:17:05.997478+00:00
-- url     : https://prove2.me/submissions/ddf8df30-43a0-4496-a299-256cf5e62940

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
theorem _root_.solution (u : Fin n → ℂ) (ξ : ℂ) (v : Fin n → ℂ) : tv ε u ξ *ᵥ v = v - (ξ * hJ ε u v) • u := by
  unfold tv
  rw [LinearMap.toMatrix'_mulVec]
  rfl
end Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
