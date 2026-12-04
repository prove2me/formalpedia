-- Prove2me | solution 1 for PositivityTheory.Sph.mk_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:07:46.548637+00:00
-- url     : https://prove2.me/submissions/ec5faa44-1dd9-4792-beee-bb021d2a5b3b

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_8e.hex_34.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsVBallSubset
import Definitions.hex_2d.hex_b5.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsIsUnitAddMul
import Definitions.hex_35.hex_69.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LattEq
import Definitions.hex_b6.hex_e2.Def_Development_WeilBound_ThetaLifts_SphericalLattices_BelowIffRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.Sph
theorem _root_.solution {t : k} {Y Y' : Matrix (Fin n) (Fin d) k} :
    Quotient.mk (bsetoid t) Y = Quotient.mk (bsetoid t) Y' ↔ Below t Y Y' ∧ Below t Y' Y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
end PositivityTheory.Sph
