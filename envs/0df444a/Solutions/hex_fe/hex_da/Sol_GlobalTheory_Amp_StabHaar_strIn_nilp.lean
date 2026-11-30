-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.strIn_nilp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:43:52.788703+00:00
-- url     : https://prove2.me/submissions/26d0ec1f-8300-4456-b87b-5f16e71efc5d

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_c6.hex_c0.Thm_GlobalTheory_Amp_StabHaar_nilp_of_strict
import Theorems.hex_c4.hex_64.Thm_GlobalTheory_Amp_StabHaar_strIn_zero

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
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (β : Fin r → ℕ) (x : UTin β → ℂ) : IsNilpotent (strIn β x) :=
  nilp_of_strict _ fun _ _ h => strIn_zero β x fun h' => h h'.1
end GlobalTheory.Amp.StabHaar
