-- Prove2me | Theorems.hex_25.hex_b3.Thm_PositivityTheory_Rg_Rs_SliceClasses_aT_comm_parGL
-- name    : PositivityTheory.Rg.Rs.SliceClasses.aT_comm_parGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:32.091826+00:00
-- url     : https://prove2.me/theorems/25b33826-deff-592a-af39-3cb2ae58ff32
-- title:
--   Slice Classes: a T comm par GL
-- statement:
--   The Slice Classes construction uses the a T comm par GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceA.lean#L182-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceA.lean#L182-L195

import Definitions.hex_c4.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_TwistedSlicesSquareIntegrable
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_d0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapelliConstantTermVanishing
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin Matrix
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
set_option linter.unusedSectionVars false

theorem PositivityTheory.Rg.Rs.SliceClasses.aT_comm_parGL {S : Finset ℕ} (N r r' : ℕ) (t : ℝ)
    (hS : ∀ q : PPos N S, ¬ IsTop r' q → ((q.1.1 : ℕ) < r ↔ (q.1.2 : ℕ) < r))
    (b : {q : PPos N S // ¬ IsTop r' q} → Ad E) :
    aT E N r t * parGL (joinPos (r := r') 0 b) = parGL (joinPos (r := r') 0 b) * aT E N r t := by sorry
