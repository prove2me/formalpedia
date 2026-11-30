-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.isUnit_det_of_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:47:23.766484+00:00
-- url     : https://prove2.me/submissions/dd71e673-beb5-4079-9580-99c76f154c5a

import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Definitions.hex_92.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAs
import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_dd.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasFDerivAtIntegralPIter
import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution {G u : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det) (hu : u ∈ Formalism.QuantumDeterminants.UH G) :
    IsUnit u.det := by
  have hu' : uᴴ * G * u = G := hu
  have h := congrArg Matrix.det hu'
  rw [Matrix.det_mul, Matrix.det_mul] at h
  rw [← h] at hG
  exact isUnit_of_mul_isUnit_right hG
end Formalism.IndefR.Tow.SobPf.Avg
