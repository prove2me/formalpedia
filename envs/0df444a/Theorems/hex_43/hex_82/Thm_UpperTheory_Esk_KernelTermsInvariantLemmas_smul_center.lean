-- Prove2me | Theorems.hex_43.hex_82.Thm_UpperTheory_Esk_KernelTermsInvariantLemmas_smul_center
-- name    : UpperTheory.Esk.KernelTermsInvariantLemmas.smul_center
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:38.36322+00:00
-- url     : https://prove2.me/theorems/43827a6e-9a05-47e6-a821-a1d7a36c8772
-- title:
--   Kernel Terms Invariant Lemmas: smul center
-- statement:
--   The Kernel Terms Invariant Lemmas construction uses the smul center property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/KernelTermsInvariantBoundedProof.lean#L116-L121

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

theorem UpperTheory.Esk.KernelTermsInvariantLemmas.smul_center (v : I) (c : GL (Fin 2) F) (hc : c ∈ Subgroup.center (GL (Fin 2) F)) (w : P) : D.r v c • w = w := by sorry
