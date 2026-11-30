-- Prove2me | Theorems.hex_2a.hex_95.Thm_PositivityTheory_Rg_Rs_SliceClasses_constantTermPar_eq_top
-- name    : PositivityTheory.Rg.Rs.SliceClasses.constantTermPar_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:39:57.893955+00:00
-- url     : https://prove2.me/theorems/2a953bc5-cee1-5cbd-b35f-f0a52edc9c78
-- title:
--   Slice Classes: constant Term Par eq top
-- statement:
--   The Slice Classes construction uses the constant Term Par eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L25-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PSliceB.lean#L25-L47

import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
import Definitions.hex_37.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Set
open scoped NumberField.AdeleRing
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.SliceClasses.constantTermPar_eq_top {p q : ℕ} (hpq : p < q) {φ : AdelicGLn.AdelicGL K n → ℂ} (hφ : Continuous φ)
    (g : AdelicGLn.AdelicGL K n) :
    constantTermPar {p, q} φ g = ∫ b, constantTerm q φ (parGL (joinPos (r := q) 0 b) * g)
      ∂(Measure.pi fun _ : {x : PPos n {p, q} // ¬ IsTop q x} => boxMeasure K) := by sorry
