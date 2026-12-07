-- Prove2me | Theorems.hex_48.hex_9e.Thm_GlobalTheory_FockInclAct_polIncl_comp_fockAct2
-- name    : GlobalTheory.FockInclAct.polIncl_comp_fockAct2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:52:57.949779+00:00
-- url     : https://prove2.me/theorems/489e8c30-3103-59d0-a69f-ff9d79e43e45
-- title:
--   Fock Incl Act: pol Incl comp fock Act2
-- statement:
--   The Fock Incl Act construction uses the pol Incl comp fock Act2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L67-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L67-L80

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))

theorem GlobalTheory.FockInclAct.polIncl_comp_fockAct2 (P Q R S : ℕ) (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (Y : Mat R S) :
    (polIncl P Q r₀ s₀).toLinearMap ∘ₗ fockAct2 P Q R S Y =
      fockAct2 P Q (R + 1) (S + 1) (extMat r₀ s₀ Y) ∘ₗ (polIncl P Q r₀ s₀).toLinearMap := by sorry
