-- Prove2me | solution 1 for GlobalTheory.NormalFamily.adjoint_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:09.06607+00:00
-- url     : https://prove2.me/submissions/7f73332e-4431-4581-b37d-80706025b86a

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_12.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalFamilyOrthogonalDecomposition
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.NormalFamily
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
namespace GlobalTheory.NormalFamily
theorem _root_.solution (T : Module.End ℂ E) (a : ℂ) :
    LinearMap.adjoint (T - a • (1 : Module.End ℂ E)) =
      LinearMap.adjoint T - (starRingEnd ℂ a) • (1 : Module.End ℂ E) := by
  rw [map_sub, LinearEquiv.map_smulₛₗ]
  congr 2
  exact star_one (Module.End ℂ E)
end GlobalTheory.NormalFamily
