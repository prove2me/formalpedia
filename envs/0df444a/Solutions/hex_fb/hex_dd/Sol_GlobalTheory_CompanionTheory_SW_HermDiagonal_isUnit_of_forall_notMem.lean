-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.HermDiagonal.isUnit_of_forall_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:51.700543+00:00
-- url     : https://prove2.me/submissions/e8e4977f-dd52-4cf8-826d-050ee1c83247

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermDiagonal
open HeckeCharacterZeroLocus.SiegelWeilU Matrix
open scoped TensorProduct
variable {B : Type} [CommRing B]
namespace GlobalTheory.CompanionTheory.SW.HermDiagonal
theorem _root_.solution {a : B} (h : ∀ m : MaximalSpectrum B, a ∉ m.asIdeal) : IsUnit a := by
  by_contra hu
  obtain ⟨M, hM, ha⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.2 hu)
  exact h ⟨M, hM⟩ ha
end GlobalTheory.CompanionTheory.SW.HermDiagonal
