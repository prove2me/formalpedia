-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.FK.shape_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:24.941132+00:00
-- url     : https://prove2.me/submissions/9b620fd0-2b27-4966-bba6-23f6f8ccfbe2

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_e2.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Glob.FK
open Matrix Loc
variable {K K' : Type} [Field K] [Field K'] {Δ : K}
variable (O : Type) [CommRing O] [Algebra O K]
namespace UpperTheory.V.Z.Sym.Glob.FK
theorem _root_.solution (n : ℕ) {m : Matrix (Fin 2) (Fin 2) (Lsq K Δ)} (h : Shape m) :
    Shape ((n : Matrix (Fin 2) (Fin 2) (Lsq K Δ)) * m) := by
  obtain ⟨h1, h2⟩ := h
  rw [← Matrix.diagonal_natCast']
  constructor <;> simp [Matrix.diagonal_mul, h1, h2, mul_comm]
end UpperTheory.V.Z.Sym.Glob.FK
