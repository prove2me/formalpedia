-- Prove2me | solution 1 for GlobalTheory.IndexVolume.pre_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:54:45.655594+00:00
-- url     : https://prove2.me/submissions/eb84d448-f94d-4b5f-ae1b-f6de28b20fda

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.IndexVolume
theorem _root_.solution {m n : Type} (B : Matrix m n 𝓀[F]) :
    pre {B} = Set.univ.pi fun i => Set.univ.pi fun j => cell (B i j) := by
  ext x
  constructor
  · rintro ⟨A, rfl, rfl⟩ i _ j _
    exact ⟨A i j, rfl, rfl⟩
  · intro h
    choose A hA hB using fun i j => h i trivial j trivial
    exact ⟨Matrix.of A, funext fun i => funext fun j => hA i j, by ext i j; exact hB i j⟩
end GlobalTheory.IndexVolume
