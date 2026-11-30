-- Prove2me | solution 1 for GlobalTheory.Amp.NormalEx.pEl_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:24:11.883139+00:00
-- url     : https://prove2.me/submissions/17fa1208-6ec6-45d5-8cee-c74a4c425c66

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
import Theorems.hex_d8.hex_a3.Thm_GlobalTheory_Amp_Rad_radical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
variable {k r : ℕ}
namespace GlobalTheory.Amp.NormalEx
theorem _root_.solution (B : Fin r → Fin (k + 1) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ) (a : Fin r) :
    pEl k r B S *ᵥ bvec (eI k r a) = bvec (eI k r a) := ((radical k r).1 B S).1 a
end GlobalTheory.Amp.NormalEx
