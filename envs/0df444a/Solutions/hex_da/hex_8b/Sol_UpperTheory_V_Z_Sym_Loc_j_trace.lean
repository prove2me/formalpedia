-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.j_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:58.446299+00:00
-- url     : https://prove2.me/submissions/85f2ab07-b330-455f-9eb4-9dd978ee1e64

import Definitions.hex_0f.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzkLaw
import Definitions.hex_17.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsOfGOrbNe
import Theorems.hex_a3.hex_d8.Thm_UpperTheory_V_Z_Sym_Loc_j_apply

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
theorem _root_.solution (j : Etau K τ →ₐ[K] Matrix (Fin 2) (Fin 2) K) (hj : (j ω).trace = τ) (x : Etau K τ) : (j x).trace = QuadraticAlgebra.trace x := by
  rw [j_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hj, QuadraticAlgebra.trace_def]
  simp; ring
end UpperTheory.V.Z.Sym.Loc
