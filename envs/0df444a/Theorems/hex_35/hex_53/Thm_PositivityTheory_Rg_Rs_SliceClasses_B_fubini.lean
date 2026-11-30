-- Prove2me | Theorems.hex_35.hex_53.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_fubini
-- name    : PositivityTheory.Rg.Rs.SliceClasses.B_fubini
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:33.143549+00:00
-- url     : https://prove2.me/theorems/3553eede-29a9-5bc8-9e76-ae4fb56dbc6c
-- title:
--   Slice Classes: B fubini
-- statement:
--   The Slice Classes construction uses the B fubini property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean#L78-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean#L78-L101

import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_c8.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_BCountable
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
variable {ι : Type} [Fintype ι]

theorem PositivityTheory.Rg.Rs.SliceClasses.B_fubini (P : ι → Prop) [DecidablePred P] (G : (ι → 𝔸[K]) → ℂ) (hG : Continuous G) :
    ∫ x, G x ∂(Measure.pi fun _ : ι => boxMeasure K) =
      ∫ v, ∫ u, G (fun i => if h : P i then u ⟨i, h⟩ else v ⟨i, h⟩)
        ∂(Measure.pi fun _ : {i // P i} => boxMeasure K) ∂(Measure.pi fun _ : {i // ¬ P i} => boxMeasure K) := by sorry
