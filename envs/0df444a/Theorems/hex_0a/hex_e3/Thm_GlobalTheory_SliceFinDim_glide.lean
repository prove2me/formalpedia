-- Prove2me | Theorems.hex_0a.hex_e3.Thm_GlobalTheory_SliceFinDim_glide
-- name    : GlobalTheory.SliceFinDim.glide
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:59:57.862146+00:00
-- url     : https://prove2.me/theorems/0ae3efc3-2e43-51e7-bc0a-f4052f3716b9
-- title:
--   Slice Fin Dim: glide
-- statement:
--   The Slice Fin Dim construction uses the glide property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L18-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFamilyFiniteDimSpan.lean#L18-L66

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_dc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SliceFinDim
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.SliceFinDim.glide {T ι : Type} (Z : T → Submodule ℂ V) (hZ : ∀ t, FiniteDimensional ℂ (Z t))
    (s : T → ι → V) (hs : ∀ t y, s t y ∈ Z t)
    (H : ∀ W : Submodule ℂ V, FiniteDimensional ℂ W → ∃ t y, s t y ∉ W) :
    ∃ (t : ℕ → T) (y : ℕ → ι) (β : ℕ → Module.Dual ℂ V), (∀ n, β n (s (t n) (y n)) = 1) ∧
      (∀ n m, n < m → ∀ v ∈ Z (t n), β m v = 0) ∧ (∀ v, ∀ᶠ n in atTop, β n v = 0) := by sorry
