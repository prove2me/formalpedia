-- Prove2me | Theorems.hex_01.hex_1e.Thm_GlobalTheory_SteepMult_CasDom_bracket_eq
-- name    : GlobalTheory.SteepMult.CasDom.bracket_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:20:36.088487+00:00
-- url     : https://prove2.me/theorems/011e3e32-974d-5a98-8a91-b3ea5517bb3a
-- title:
--   Cas Dom: bracket eq
-- statement:
--   The Cas Dom construction uses the bracket eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L169-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirSectionSumIdentity.lean#L169-L186

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_c1.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryTAct
import Definitions.hex_4e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointBlockOrthogonalityStatement
import Definitions.hex_27.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirSectionSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.CasDom
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.SteepMult.CasDom.bracket_eq {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    (hU : IsUnitary actW B) (x : (Fin 1 → NC R S) → W) :
    (formT 1 B x (GlobalTheory.BlockReps.casK (tAct 1 actW) x)).re - ((R + S : ℕ) : ℝ) * (formT 1 B x x).re -
        (formT 1 B x (fun h => GlobalTheory.BlockReps.casK actW (x h))).re =
      ∑ a, ∑ b, (if sameBlock a b then
        2 * (formT 1 B (factorOp 1 0 (Eab b a) x) (fun h => actW (Eab b a) (x h))).re else 0) := by sorry
