-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.herm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:34:59.416047+00:00
-- url     : https://prove2.me/submissions/fe7ca98c-bd49-438c-a766-2ee795d52b1b

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_cd.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TwoFlagsGramNumberMulTopMinorNormLeTwoPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LemA
variable {m : ℕ} {H : Matrix (Fin m) (Fin m) ℂ}
namespace GlobalTheory.Amp.LemA
theorem _root_.solution (hH : Hᴴ = H) (v w : Fin m → ℂ) : star (herm H v w) = herm H w v := by
  unfold herm
  rw [← star_dotProduct_star, star_star, star_mulVec, hH, ← Matrix.dotProduct_mulVec]
end GlobalTheory.Amp.LemA
