-- Prove2me | Theorems.hex_09.hex_00.Thm_GlobalTheory_KZ_H3_adj_of_near
-- name    : GlobalTheory.KZ.H3.adj_of_near
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:01:04.015791+00:00
-- url     : https://prove2.me/theorems/09004374-e3ad-5482-b5dd-bc132669f731
-- title:
--   H3: adj of near
-- statement:
--   The H3 construction uses the adj of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomogeneousPolyCocycleDiffCoboundaryOfEqOn.lean#L34-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HomogeneousPolyCocycleDiffCoboundaryOfEqOn.lean#L34-L117

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_f0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocycleIsCoboundaryOfNegCentralElementStatement
import Definitions.hex_8d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsScalarGamma1CapGamma0ModLevelStatement
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLawsStatement
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCocycleDiffCoboundaryOfEqOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3

theorem GlobalTheory.KZ.H3.adj_of_near : ∀ (N l w n : ℕ), 0 < N → l.Prime → l ≠ 2 → ¬ l ∣ N → Odd w →
    ∀ z z' : SL(2, ℤ) → MvPolynomial (Fin 2) (ZMod (l ^ n)), IsCoc w (Gam N l) z → IsCoc w (Gam N l) z' →
    Near z z' → ∃ p : MvPolynomial (Fin 2) (ZMod (l ^ n)), p.IsHomogeneous w ∧
      ∀ γ ∈ Gam N l, z γ - z' γ = slP (γ : Matrix (Fin 2) (Fin 2) ℤ) p - p := by sorry
