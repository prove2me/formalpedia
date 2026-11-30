-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.measurable_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:13:32.271053+00:00
-- url     : https://prove2.me/submissions/772d9f8e-7ea1-4646-90fd-753f7cc5bba0

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_HaarInversion_measurable_mulM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
variable {j : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution {α : Type*} [MeasurableSpace α] {u v : α → Mat k r}
    (hu : Measurable fun a => (Matrix.of.symm (u a) : Mt k r)) (hv : Measurable fun a => (Matrix.of.symm (v a) : Mt k r)) :
    Measurable fun a => (Matrix.of.symm (u a * v a) : Mt k r) :=
  GlobalTheory.HaarInversion.measurable_mulM hu hv
end GlobalTheory.Amp.StabHaar
