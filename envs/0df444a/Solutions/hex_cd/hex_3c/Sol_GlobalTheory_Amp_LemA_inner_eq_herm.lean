-- Prove2me | solution 1 for GlobalTheory.Amp.LemA.inner_eq_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:22:35.976494+00:00
-- url     : https://prove2.me/submissions/192ef9c0-86c7-44fb-bf5e-849e3c75216b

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
theorem _root_.solution (p q : EuclideanSpace ℂ (Fin m)) (hp : H *ᵥ p.ofLp = p.ofLp) :
    ⟪q, p⟫_ℂ = herm H p.ofLp q.ofLp := by
  unfold herm
  rw [hp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
end GlobalTheory.Amp.LemA
