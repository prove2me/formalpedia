-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.hasTr_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:26:12.439604+00:00
-- url     : https://prove2.me/submissions/b19d9b89-69be-4e1a-8bd0-24784f8b5de8

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_31.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinSLoc
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Z.Sym.Loc QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {K K' : Type} [Field K] [Field K'] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (f : K →+* K') {γ : DX Δ} {γ' : DX (f Δ)} (e : mt γ' = (mt γ).map (lmap f Δ)) (h : HasTr γ τ) : HasTr γ' (f τ) := by
  constructor
  · rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h.1, map_one]
  · have := congrArg (lmap f Δ) h.2
    rw [e, trace_fin_two, map_apply, map_apply, ← map_add, ← trace_fin_two, this]
    ext <;> simp [lmap, QuadraticAlgebra.algebraMap_eq]
end UpperTheory.V.Z.Sym.Glob
