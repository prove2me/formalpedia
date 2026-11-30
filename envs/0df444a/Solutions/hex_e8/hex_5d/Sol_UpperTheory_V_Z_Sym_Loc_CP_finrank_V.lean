-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.CP.finrank_V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:41.276134+00:00
-- url     : https://prove2.me/submissions/6a26fce2-53ff-4822-9639-5d64e2fb0849

import Definitions.hex_39.hex_1f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_IsUnimodularCliffordLatticeStabilizer
import Definitions.hex_52.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LatticeFrames_LatticeHomothetyOfEqUnimodular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.CP
open QuadraticAlgebra
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
  {c t s : K} {ε : Oˣ} {β : Etau K τ}
namespace UpperTheory.V.Z.Sym.Loc.CP
theorem _root_.solution : Module.finrank K (K × Etau K τ) = 3 := by
  rw [Module.finrank_prod, Module.finrank_self]
  exact congrArg (1 + ·) (QuadraticAlgebra.finrank_eq_two (-1 : K) τ)
end UpperTheory.V.Z.Sym.Loc.CP
