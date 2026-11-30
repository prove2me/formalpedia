-- Prove2me | Theorems.hex_04.hex_7f.Thm_GlobalTheory_LeadingMinorInv_mul_flagMat
-- name    : GlobalTheory.LeadingMinorInv.mul_flagMat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T03:20:30.822108+00:00
-- url     : https://prove2.me/theorems/047f2655-ee9d-48a8-97b4-a78ed43679d0
-- title:
--   Leading Minor Inv: mul flag Mat
-- statement:
--   The Leading Minor Inv construction uses the mul flag Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeadingMinorInvariant.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeadingMinorInvariant.lean#L55-L57

import Mathlib
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_ac.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingMinorInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.LeadingMinorInv
open Formalism.QuantumDeterminants

theorem GlobalTheory.LeadingMinorInv.mul_flagMat (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (i) (b) :
    (g * flagMat k r z) i b = (g *ᵥ fvec k r z b) i := by sorry
