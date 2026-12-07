-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSmooth.nsg_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:37:38.780107+00:00
-- url     : https://prove2.me/submissions/9e828a15-a9fe-4eb4-b1e3-eca0068411a0

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenKerOfContinuous
import Definitions.hex_74.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSmoothnessHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [CommRing E] [Nontrivial E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace GlobalTheory.CompanionTheory.WeilSmooth
theorem _root_.solution (t : Eˣ) : nsg E (Algebra.norm F (t : E)) = 1 := by
  rw [nsg, if_pos ⟨t, rfl⟩]
end GlobalTheory.CompanionTheory.WeilSmooth
