-- Prove2me | Theorems.hex_04.hex_e5.Thm_GlobalTheory_DensityProductCompare_multipliable_eulerFac
-- name    : GlobalTheory.DensityProductCompare.multipliable_eulerFac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:47:07.222638+00:00
-- url     : https://prove2.me/theorems/04e5a0b5-2457-5db1-a921-f2fbef2bcd9d
-- title:
--   Density Product Compare: multipliable euler Fac
-- statement:
--   The Density Product Compare construction uses the multipliable euler Fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultipliableEulerFac.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MultipliableEulerFac.lean#L15-L23

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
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

theorem GlobalTheory.DensityProductCompare.multipliable_eulerFac (E : Type) [Field E] [NumberField E] [StarRing E]
    (hE : Formalism.HermitianLatticesTheory.IsCMUnram E) (M : ℕ) (hM : 2 ≤ M) :
    Multipliable (fun P : {P : Ideal (𝓞 E) // P.IsMaximal} => Formalism.HermitianLatticesTheory.eulerFac E M P.1) := by sorry
