-- Prove2me | Theorems.hex_2f.hex_08.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_kt_mul_center
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.kt_mul_center
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:06:09.146879+00:00
-- url     : https://prove2.me/theorems/2f08fac6-c928-57fe-bbc9-5c7bbd69bb07
-- title:
--   Kernel Terms Invariant Lemmas: kt mul center
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the kt mul center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L150-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L150-L165

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_e6.hex_46.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelTermsInvariantBoundedProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk
open UpperTheory.Esk.KernelTermsInvariantLemmas
variable {F I Gf ι : Type} [Field F] [Group Gf] [Fintype I] [Fintype ι] (D : Dat F I Gf)

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.kt_mul_center (hB : B1b) (k : I → ℕ) (a : ι → Gf) (hC : D.Compat k) (γ c : GL (Fin 2) F)
    (hc : c ∈ Subgroup.center (GL (Fin 2) F)) (z : X I) (x : Gf) :
    D.kt k a (γ * c) z x = D.kt k a γ z x := by sorry
