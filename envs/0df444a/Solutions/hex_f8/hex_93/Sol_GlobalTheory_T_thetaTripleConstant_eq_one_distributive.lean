-- Prove2me | solution 1 for GlobalTheory.T.thetaTripleConstant_eq_one_distributive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:23:23.911137+00:00
-- url     : https://prove2.me/submissions/a9429e87-1e89-44c5-a974-ec246cf66d9d

import Mathlib
import Definitions.hex_5b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqOneDistributive
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_6c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqOneDistributiveStatement
import Theorems.hex_11.hex_e9.Thm_GlobalTheory_DistTriple_const_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (A₁ A₂ A₃ : AddSubgroup (VC D N N')) (e : VC D N N' → ℂ) (μ : ℂ), Trip D T A₁ A₂ A₃ e μ → Dist A₁ A₂ A₃ → μ = 1 := by
  first | exact @GlobalTheory.DistTriple.const_eq_one | exact GlobalTheory.DistTriple.const_eq_one | (intros; apply GlobalTheory.DistTriple.const_eq_one <;> assumption)
end _root_.GlobalTheory.T
