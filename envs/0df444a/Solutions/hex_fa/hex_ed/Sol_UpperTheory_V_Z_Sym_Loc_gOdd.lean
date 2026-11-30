-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.gOdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:34.615754+00:00
-- url     : https://prove2.me/submissions/da523d37-c9f4-4c06-b64a-605fd513af97

import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Definitions.hex_a1.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_GOdd
import Theorems.hex_4a.hex_6c.Thm_UpperTheory_V_Z_Sym_Loc_exists_of_gOrb_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution : UpperTheory.V.Z.Sym.Loc.GOdd := by
  intro O K _ _ _ _ _ Δ τ L j χ z _ hj h
  by_contra h'
  obtain ⟨s, u, t, h1, -⟩ := exists_of_gOrb_ne hj h'
  exact h ⟨u, s, s.ne_zero, h1⟩
end UpperTheory.V.Z.Sym.Loc
