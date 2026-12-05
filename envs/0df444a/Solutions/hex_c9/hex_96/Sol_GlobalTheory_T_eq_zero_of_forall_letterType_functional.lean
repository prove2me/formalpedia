-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_forall_letterType_functional
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:24.8631+00:00
-- url     : https://prove2.me/submissions/f61af006-7ddd-4062-8077-d5d448368a92

import Mathlib
import Definitions.hex_d9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfForallLetterTypeFunctional
import Mathlib
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_62.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfForallLetterTypeFunctionalStatement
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
theorem solution : ∀ {L U D F k : Type} [Field L] [Field U] [AddCommGroup D] [Module L D] (m : U →+* Module.End L D) [Field F] [Field k] [Algebra k L] [Algebra k U] [Algebra k F] [Algebra U F] [IsScalarTower k U F] [IsAlgClosed F] [FiniteDimensional k L] [Algebra.IsSeparable k L] [Module U D] [FiniteDimensional U D], (∀ (c : U) (x : D), c • x = m c x) → (∀ (c : k) (x : D), m (algebraMap k U c) x = algebraMap k L c • x) → ∀ x : D, (∀ s : L →ₐ[k] F, ∀ f ∈ GlobalTheory.Pst.LetterDim.letterHom m (s : L →+* F) (algebraMap U F), f x = 0) → x = 0 := by
  first | exact @GlobalTheory.LetterSep.eq_zero_of_forall_letterHom | exact GlobalTheory.LetterSep.eq_zero_of_forall_letterHom | (intros; apply GlobalTheory.LetterSep.eq_zero_of_forall_letterHom <;> assumption)
