-- Prove2me | Theorems.hex_01.hex_5f.Thm_PositivityTheory_Rg_Rs_SliceClasses_B_shear
-- name    : PositivityTheory.Rg.Rs.SliceClasses.B_shear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:34:05.167309+00:00
-- url     : https://prove2.me/theorems/015f4230-a2d0-4863-9524-a9c28b69bde3
-- title:
--   Slice Classes: B shear
-- statement:
--   The Slice Classes construction uses the B shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean#L103-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/BCountable.lean#L103-L128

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

theorem PositivityTheory.Rg.Rs.SliceClasses.B_shear (P : ι → Prop) [DecidablePred P] (f : (ι → 𝔸[K]) → ℂ) (hf : Continuous f)
    (hper : ∀ (ξ : ι → K) x, f (fun i => algebraMap K 𝔸[K] (ξ i) + x i) = f x)
    (ℓ : (ι → 𝔸[K]) → (ι → 𝔸[K])) (hℓc : Continuous ℓ) (hℓ1 : ∀ x i, ¬ P i → ℓ x i = 0)
    (hℓ2 : ∀ x y, (∀ i, ¬ P i → x i = y i) → ℓ x = ℓ y) :
    ∫ x, f (x - ℓ x) ∂(Measure.pi fun _ : ι => boxMeasure K) = ∫ x, f x ∂(Measure.pi fun _ : ι => boxMeasure K) := by sorry
