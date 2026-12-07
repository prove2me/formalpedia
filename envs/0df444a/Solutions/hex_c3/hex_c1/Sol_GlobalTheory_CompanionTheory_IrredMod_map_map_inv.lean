-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IrredMod.map_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:15:42.804581+00:00
-- url     : https://prove2.me/submissions/63083540-647d-4203-bc3b-149b3ad694d8

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {K : Type*} [Group K]
namespace GlobalTheory.CompanionTheory.IrredMod
theorem _root_.solution (π : K →* (X →L[ℂ] X)) (g : K) (v : X) : π g (π g⁻¹ v) = v := by
  have : π g * π g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg (fun S : X →L[ℂ] X => S v) this
end GlobalTheory.CompanionTheory.IrredMod
