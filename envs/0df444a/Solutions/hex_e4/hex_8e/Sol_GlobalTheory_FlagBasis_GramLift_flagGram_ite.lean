-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.flagGram_ite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:57:07.730142+00:00
-- url     : https://prove2.me/submissions/4508daa7-5ebc-4ef2-8639-b86f9607ef79

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation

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
variable {R : Type} [CommRing R] {n ρ k : ℕ} {i j : Fin n}
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution {p : Prop} [Decidable p] (h : j.val = dualIdx ρ k i.val ↔ p) (h' : i.val ≠ ρ + k) :
    flagGram R n ρ k i j = if p then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp]; exact (if_pos (h.2 hp)).trans (if_neg h')
  · rw [if_neg hp]; exact if_neg fun hh => hp (h.1 hh)
end GlobalTheory.FlagBasis.GramLift
