-- Prove2me | Theorems.hex_35.hex_b5.Thm_P2M_GlobalTheory_UnipFlagCore_cT_cT__e54749c3b5ee
-- name    : P2M_GlobalTheory_UnipFlagCore_cT_cT__e54749c3b5ee
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:40:44.634627+00:00
-- url     : https://prove2.me/theorems/35b5cff7-c4dd-5b60-b8cc-696c86d75f20
-- title:
--   P2 M Global Theory Unip Flag Core c T c T  e54749c3b5ee: P2 M Global Theory Unip Flag Core c T c T  e54749c3b5ee
-- statement:
--   The P2 M Global Theory Unip Flag Core c T c T  e54749c3b5ee construction uses the P2 M Global Theory Unip Flag Core c T c T  e54749c3b5ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L376-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CocompactOfMemIffAdelic.lean#L376-L377

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CocompactOfMemIffAdelic
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_AutFunCompare_inclA_injective
import Theorems.hex_f9.hex_59.Thm_GlobalTheory_AutFunCompare_tens_cocompact
import Theorems.hex_68.hex_88.Thm_P2M_GlobalTheory_AutFunCompare_cT_cT__3607afe2c5c7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.UnipFlagCore
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.AutFunCompare (tens_cocompact inclA_injective)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (hσ : ∀ x, σ (σ x) = x) (hJ : IsHermND σ J)
include hσ hJ

theorem P2M_GlobalTheory_UnipFlagCore_cT_cT__e54749c3b5ee {m p : Type} (A : Matrix m p E) : cT (σ : E →+* E) (cT (σ : E →+* E) A) = A := by sorry

alias «GlobalTheory».«UnipFlagCore».«cT_cT'» := P2M_GlobalTheory_UnipFlagCore_cT_cT__e54749c3b5ee
