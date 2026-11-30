-- Prove2me | solution 1 for GlobalTheory.DensityProductCompare.localDensity_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:58:43.80904+00:00
-- url     : https://prove2.me/submissions/f5b54cb6-9fa6-41a6-b2bd-253fc0fbedbf

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
import Theorems.hex_17.hex_4a.Thm_GlobalTheory_DensityProductCompare_dualIndex_eq
import Theorems.hex_d4.hex_2d.Thm_GlobalTheory_DensityProductCompare_eulerInv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable (F : Type) [Field F] [NumberField F]
variable (E : Type) [Field E] [Algebra F E]
namespace GlobalTheory.DensityProductCompare
theorem _root_.solution : IndefiniteRowSideFullHecke.LocalDualIndex.localDensity F E = IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.locDens F E := by
  funext ψ M v
  unfold IndefiniteRowSideFullHecke.LocalDualIndex.localDensity IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.locDens
  rw [dualIndex_eq, eulerInv_eq]
end GlobalTheory.DensityProductCompare
