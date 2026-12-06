-- Prove2me | Theorems.hex_42.hex_fe.Thm_UpperTheory_algebraicModSubmodule_qdet_block_of_glRel
-- name    : UpperTheory.algebraicModSubmodule_qdet_block_of_glRel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:29:15.71316+00:00
-- url     : https://prove2.me/theorems/42fe2bcc-6c98-5594-bfe6-a638efbbf6b4
-- title:
--   Upper Theory: algebraic Mod Submodule qdet block of gl Rel
-- statement:
--   The Upper Theory construction uses the algebraic Mod Submodule qdet block of gl Rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AlgebraicModSubmoduleQdetBlockOfGlRel.lean#L239-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/AlgebraicModSubmoduleQdetBlockOfGlRel.lean#L239-L270

import Mathlib
import Definitions.hex_59.hex_76.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ULieDefs
import Definitions.hex_b8.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsQdetEqPowAddSumCoeffMemSpan
import Definitions.hex_a9.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralEvalOfMonicMulIsIntegral
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_ed.hex_fe.Def_Development_AutomorphicArithmetic_DivisorFrames_AlgebraicModSubmoduleQdetBlockOfGlRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ULie
open scoped TensorProduct
open UpperTheory.QuantumDeterminantBlockAnnihilators

theorem UpperTheory.algebraicModSubmodule_qdet_block_of_glRel :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (r m : ℕ) (X : Fin (r + m) → Fin (r + m) → Module.End ℂ V), Formalism.REAL.GlRel X →
        ∀ W N N' : Submodule ℂ V, (∀ p q, ∀ x ∈ W, X p q x ∈ W) → (∀ p q, ∀ x ∈ N, X p q x ∈ N) →
        N' = N ⊔ Submodule.span ℂ {y | ∃ (p : Fin r) (q : Fin m), ∃ x ∈ W, y = X (Fin.castAdd m p) (Fin.natAdd r q) x} →
        ∀ v ∈ W, (∀ u : ℂ, ∃ P : Polynomial ℂ, P ≠ 0 ∧ Polynomial.aeval (Formalism.REAL.qdet X u) P v ∈ N) →
        (∀ p q : Fin r, ∀ x ∈ N', X (Fin.castAdd m p) (Fin.castAdd m q) x ∈ N') ∧
        (∀ u : ℂ, ∃ P : Polynomial ℂ, P ≠ 0 ∧ Polynomial.aeval (Formalism.REAL.qdet (fun p q : Fin r => X (Fin.castAdd m p) (Fin.castAdd m q)) u) P v ∈ N') ∧
        (∀ u : ℂ, ∃ P : Polynomial ℂ, P ≠ 0 ∧ Polynomial.aeval (Formalism.REAL.qdet (fun p q : Fin m => X (Fin.natAdd r p) (Fin.natAdd r q)) u) P v ∈ N') := by sorry
