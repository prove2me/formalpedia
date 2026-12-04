-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.afg_of_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:56.202493+00:00
-- url     : https://prove2.me/submissions/fa05cc02-36e5-42f4-959d-a20064f054b4

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution {M N : Type 1} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (c : R) (f : M →ₗ[R] N)
    (hf : Function.Bijective f) (h : AFG c N) : AFG c M := by
  obtain ⟨n, N₀, hN, hx⟩ := h
  let e := LinearEquiv.ofBijective f hf
  refine ⟨n, N₀.map e.symm.toLinearMap, hN.map _, fun x => ⟨c ^ n • e x, hx (e x), ?_⟩⟩
  simp
end GlobalTheory.CompanionTheory.LiftLat
