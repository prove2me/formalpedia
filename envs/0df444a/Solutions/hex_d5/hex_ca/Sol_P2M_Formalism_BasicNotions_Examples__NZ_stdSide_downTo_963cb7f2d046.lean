-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_stdSide_downTo_963cb7f2d046
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:03:34.058361+00:00
-- url     : https://prove2.me/submissions/15f7ea0d-fdc2-4d7d-853f-94bd63238519

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
variable (D : D7) (c : CentralCharacterOne D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (μ) (j : ℕ) : (stdSide D c b).downTo μ j = LinearMap.id := by
  induction j with
  | zero => rfl
  | succ j ih => show ((stdSide D c b).downTo μ j).comp LinearMap.id = _; rw [ih]; rfl
end Formalism.BasicNotions.Examples₂.NZ
