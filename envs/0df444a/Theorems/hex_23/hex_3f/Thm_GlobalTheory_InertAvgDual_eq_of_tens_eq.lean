-- Prove2me | Theorems.hex_23.hex_3f.Thm_GlobalTheory_InertAvgDual_eq_of_tens_eq
-- name    : GlobalTheory.InertAvgDual.eq_of_tens_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:17:02.738995+00:00
-- url     : https://prove2.me/theorems/233f6f5d-bdb0-507c-9567-d92425231e2a
-- title:
--   Inert Avg Dual: eq of tens eq
-- statement:
--   The Inert Avg Dual construction uses the eq of tens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftVOneMul.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftVOneMul.lean#L29-L40

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftVOneMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertAvgDual
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InertAvgDual.eq_of_tens_eq {κ : Type} [Fintype κ] (v : Pl F) {R : (κ → AF F) → ℂ} (hR0 : R 0 ≠ 0)
    (hRv : ∀ x z, At (evFin F v) z → R (x + z) = R x) {φ₁ φ₂ : (κ → Fv F v) → ℂ}
    (h : tens (evFin F v) φ₁ R = tens (evFin F v) φ₂ R) : φ₁ = φ₂ := by sorry
