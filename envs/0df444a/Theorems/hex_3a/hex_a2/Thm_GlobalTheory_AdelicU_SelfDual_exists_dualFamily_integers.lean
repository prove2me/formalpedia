-- Prove2me | Theorems.hex_3a.hex_a2.Thm_GlobalTheory_AdelicU_SelfDual_exists_dualFamily_integers
-- name    : GlobalTheory.AdelicU.SelfDual.exists_dualFamily_integers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:51:16.56379+00:00
-- url     : https://prove2.me/theorems/3aa25b16-cf01-5b5e-b980-36b74ceacc04
-- title:
--   Self Dual: exists dual Family integers
-- statement:
--   The Self Dual construction uses the exists dual Family integers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L61-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L61-L72

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AdelicU.SelfDual.exists_dualFamily_integers :
    ∃ (k : ℕ) (s : Fin k → 𝓞 E) (φ : Fin k → E →ₗ[F] F),
      (∀ (x : 𝓞 E) j, φ j x ∈ (algebraMap (𝓞 F) F).range) ∧ ∀ x, ∑ j, φ j x • (s j : E) = x := by sorry
