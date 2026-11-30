-- Prove2me | Theorems.hex_37.hex_5f.Thm_GlobalTheory_Chamber_ResM_term_eq
-- name    : GlobalTheory.Chamber.ResM.term_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:21:25.683306+00:00
-- url     : https://prove2.me/theorems/375fce66-5a6e-57b1-b8e0-34ee45b0bea7
-- title:
--   Res M: term eq
-- statement:
--   The Res M construction uses the term eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZero.lean#L54-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicResidueSumZero.lean#L54-L74

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}

theorem GlobalTheory.Chamber.ResM.term_eq {𝔞 : Submodule ℝ (A0 k)} {Q : Finset (SV k)} {c : Finset (SV k) → A0 k → ℂ} (hc : IsGMFam 𝔞 c)
    {b x : A0 k} {P : Finset (SV k)} (hP : P ∈ parP 𝔞 Q) {u : SV k} (hu : u ∈ P \ Q) (hx : ⟪x, rt P u⟫_ℝ = 0) :
    term Q c b x P u = ((wallFac Q (P.erase u) x : ℝ) : ℂ) * ((‖rt P u‖ : ℝ) : ℂ) *
      (Complex.I ^ ((P.erase u \ Q).card + 1))⁻¹ * c (P.erase u) x * ((⟪rt P u, b⟫_ℝ : ℝ) : ℂ)⁻¹ := by sorry
