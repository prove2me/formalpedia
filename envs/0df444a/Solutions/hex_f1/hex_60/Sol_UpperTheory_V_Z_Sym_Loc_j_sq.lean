-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.j_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:30.002126+00:00
-- url     : https://prove2.me/submissions/ae7e2981-af09-4fe3-9867-1a4abeb5e3d2

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K) : j ω * j ω = τ • j ω - 1 := by
  rw [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_add, map_add, map_smul, map_smul, map_one,
    neg_smul, one_smul]
  abel
end UpperTheory.V.Z.Sym.Loc
