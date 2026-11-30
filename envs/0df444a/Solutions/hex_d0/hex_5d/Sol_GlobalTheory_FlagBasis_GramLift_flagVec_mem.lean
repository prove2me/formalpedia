-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.flagVec_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:18.56258+00:00
-- url     : https://prove2.me/submissions/aef5c4a1-7ac3-42df-84b1-e140fac84ccf

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
import Theorems.hex_f1.hex_73.Thm_GlobalTheory_FlagBasis_GramLift_flagVec_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable {I : AutInst} {g : ℕ} {ρ k : ℕ} {e0 f0 : Fin ρ → VA I} {z0 : VA I} {bw bwd : Fin k → VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)}
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution (hR : IsRefFrame I g e0 f0 z0 bw bwd ew) (j : ℕ) (hj : j < 2 * ρ + k + 1) :
    flagVec e0 f0 z0 bw bwd j ∈ I.Lf := by
  obtain ⟨⟨hef, hz, hb⟩, -⟩ := hR
  rcases flagVec_cases e0 f0 z0 bw bwd j hj with ⟨a, -, -, hv⟩ | ⟨l, -, -, hv⟩ | ⟨-, -, hv⟩ | ⟨a, -, -, hv⟩ <;> rw [hv]
  · exact (hef a).1
  · exact add_mem (hb l).1 (hb _).2
  · exact hz
  · exact (hef a).2
end GlobalTheory.FlagBasis.GramLift
