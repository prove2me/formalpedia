-- Prove2me | solution 2 for GlobalTheory.T.unitary_form_orthogonal_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:07:15.516278+00:00
-- url     : https://prove2.me/submissions/edb0e906-d290-44b6-b1e2-4db927b092a8

import Mathlib
import Definitions.hex_a2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFormOrthogonalComplement
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFormOrthogonalComplementStatement
import Theorems.hex_55.hex_2f.Thm_GlobalTheory_SteepMult_orthogonal_kstable_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), IsUnitary actW B →
    ∀ U : Submodule ℂ W, KStable actW U → KStable actW (U.orthogonalBilin B) ∧ U ⊔ U.orthogonalBilin B = ⊤ := by
  first | exact @GlobalTheory.SteepMult.orthogonal_kstable_compl | exact GlobalTheory.SteepMult.orthogonal_kstable_compl | (intros; apply GlobalTheory.SteepMult.orthogonal_kstable_compl <;> assumption)
end _root_.GlobalTheory.T
