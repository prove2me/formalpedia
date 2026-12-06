-- Prove2me | solution 2 for GlobalTheory.T.eq_zero_of_forall_letterType_functional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:34.964794+00:00
-- url     : https://prove2.me/submissions/e045bf42-9316-46b8-a541-1b7fdb3ef132

import Mathlib
import Definitions.hex_d9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfForallLetterTypeFunctional
import Mathlib
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_62.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfForallLetterTypeFunctionalStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_40.hex_cf.Thm_GlobalTheory_LetterSep_eq_zero_of_forall_letterHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {L U D F k : Type} [Field L] [Field U] [AddCommGroup D] [Module L D] (m : U →+* Module.End L D) [Field F] [Field k] [Algebra k L] [Algebra k U] [Algebra k F] [Algebra U F] [IsScalarTower k U F] [IsAlgClosed F] [FiniteDimensional k L] [Algebra.IsSeparable k L] [Module U D] [FiniteDimensional U D], (∀ (c : U) (x : D), c • x = m c x) → (∀ (c : k) (x : D), m (algebraMap k U c) x = algebraMap k L c • x) → ∀ x : D, (∀ s : L →ₐ[k] F, ∀ f ∈ GlobalTheory.Pst.LetterDim.letterHom m (s : L →+* F) (algebraMap U F), f x = 0) → x = 0 := by
  first | exact @GlobalTheory.LetterSep.eq_zero_of_forall_letterHom | exact GlobalTheory.LetterSep.eq_zero_of_forall_letterHom | (intros; apply GlobalTheory.LetterSep.eq_zero_of_forall_letterHom <;> assumption)
end _root_.GlobalTheory.T
