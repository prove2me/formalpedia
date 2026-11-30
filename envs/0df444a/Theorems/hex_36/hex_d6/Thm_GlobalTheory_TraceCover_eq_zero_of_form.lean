-- Prove2me | Theorems.hex_36.hex_d6.Thm_GlobalTheory_TraceCover_eq_zero_of_form
-- name    : GlobalTheory.TraceCover.eq_zero_of_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:12.841899+00:00
-- url     : https://prove2.me/theorems/36d67cf7-34ab-4e2c-be57-1642777d15b8
-- title:
--   Trace Cover: eq zero of form
-- statement:
--   The Trace Cover construction uses the eq zero of form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeCoveringOfTraceDualLowerBound.lean#L173-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeCoveringOfTraceDualLowerBound.lean#L173-L178

import Mathlib
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_27.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransferenceCoverHolds
import Definitions.hex_1b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeCoveringOfTraceDualLowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.HN Formalism.HermitianLatticesTheory Matrix NumberField Finset
open GlobalTheory GlobalTheory.TraceCover
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
omit [IsTotallyComplex K] [Fintype ι] [NumberField K]

theorem GlobalTheory.TraceCover.eq_zero_of_form (M : InfinitePlace K → ((ι → ℂ) ≃ₗ[ℂ] (ι' → ℂ)))
    (u : PiLp 2 (fun _ : InfinitePlace K × ι' => ℂ)) (h : ∀ w, form M u w = 0) : u = 0 := by sorry
