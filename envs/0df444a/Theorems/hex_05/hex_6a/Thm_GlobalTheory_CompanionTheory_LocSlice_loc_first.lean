-- Prove2me | Theorems.hex_05.hex_6a.Thm_GlobalTheory_CompanionTheory_LocSlice_loc_first
-- name    : GlobalTheory.CompanionTheory.LocSlice.loc_first
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:46.270274+00:00
-- url     : https://prove2.me/theorems/056a8321-a949-5b45-91ce-9b78c645c20c
-- title:
--   Loc Slice: loc first
-- statement:
--   The Loc Slice construction uses the loc first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L210-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralCompactLe.lean#L210-L239

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem GlobalTheory.CompanionTheory.LocSlice.loc_first (hT : SizeT) (hM : MultC) (hI : InterpolationL2Bound) (D : Dom E a b) (K : ℕ) (F : H E a b → ℂ)
    (hF : Continuous F) (hinv : LeftInv (fun _ : Unit => F)) (hW : WL2 D K (fun _ : Unit => F))
    (hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun x y => F (x, y)))) (y₀ : GA E b)
    (μ : Measure (GA E a)) (hμ : μ.IsHaarMeasure) :
    ∃ (C : ℝ) (M : ℕ), ∀ S : Set (GA E a), IsCompact S → ∀ (n : ℕ) (R : ℝ), 0 ≤ R →
      Mult S n → (∀ g ∈ S, logSize g ≤ R) →
      ∫⁻ g in S, ‖F (g, y₀)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (C * n * (1 + R) ^ M) := by sorry
