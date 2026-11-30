-- Prove2me | solution 1 for GlobalTheory.LatFacts.isLattice_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:12:13.310633+00:00
-- url     : https://prove2.me/submissions/717899b3-7500-41b6-a970-944b5e71fb5b

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase Module
noncomputable section
open GlobalTheory GlobalTheory.LatFacts
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.LatFacts
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin j → E)) (h : Submodule.IsLattice E Λ) :
    Submodule.IsLattice ℚ (Λ.restrictScalars ℤ) where
  fg := by
    have : Module.Finite (𝓞 E) Λ := Module.Finite.iff_fg.2 h.fg
    have : Module.Finite ℤ Λ := Module.Finite.trans (𝓞 E) Λ
    exact Module.Finite.iff_fg.1 (this : Module.Finite ℤ (Λ.restrictScalars ℤ))
  span_eq_top := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Submodule.span E (Λ : Set (Fin j → E)) := by rw [h.span_eq_top]; trivial
    obtain ⟨n, c, v, rfl⟩ := Submodule.mem_span_set'.1 hy
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← (integralBasis E).sum_repr (c i), Finset.sum_smul]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [smul_assoc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [integralBasis_apply, algebraMap_smul]
    exact Λ.smul_mem _ (v i).2
end GlobalTheory.LatFacts
