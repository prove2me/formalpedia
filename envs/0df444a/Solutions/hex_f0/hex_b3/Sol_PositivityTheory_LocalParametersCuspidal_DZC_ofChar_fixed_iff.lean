-- Prove2me | solution 1 for PositivityTheory.LocalParametersCuspidal.DZC.ofChar_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:08:06.456138+00:00
-- url     : https://prove2.me/submissions/57440573-8eac-4971-a70d-fa6fe8b4e3ba

import Mathlib
import Definitions.hex_bd.hex_2c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroCuspidalLL_1bce63c678141676
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_FixedOfCharNeBotIff
import Theorems.hex_8a.hex_94.Thm_PositivityTheory_LocalParametersCuspidal_DZC_fixed_ne_bot_of_equiv
import Theorems.hex_bd.hex_ba.Thm_PositivityTheory_LocalParametersCuspidal_DZC_fixed_ofChar_ne_bot_iff
import Theorems.hex_6f.hex_a3.Thm_PositivityTheory_LocalParametersCuspidal_DZC_val_lt_one_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_96.hex_28.Thm_GlobalTheory_StepData_exists_mem_KOne
import Theorems.hex_e2.hex_b1.Thm_GlobalTheory_StepData_tame_det_of_mem_KOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.LocalParametersCuspidal PositivityTheory.LocalParametersCuspidal.DZC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
namespace PositivityTheory.LocalParametersCuspidal.DZC
theorem _root_.solution (χ : (w.adicCompletion E)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    fixed (IrrGL.ofChar χ hχ : IrrGL (w.adicCompletion E)).rep
        (KOne (w.adicCompletion E) (Fin (IrrGL.ofChar χ hχ : IrrGL (w.adicCompletion E)).1)) ≠ ⊥ ↔
      ∀ u : (w.adicCompletion E)ˣ, Valued.v ((u : w.adicCompletion E) - 1) < 1 → χ u = 1 := by
  let e : (IrrRep.det (Fin 1) χ hχ).ρ.Equiv (IrrRep.det (Fin 1) χ hχ).cl.rep.ρ := equivRep _
  have key : fixed (IrrGL.ofChar χ hχ : IrrGL (w.adicCompletion E)).rep
        (KOne (w.adicCompletion E) (Fin (IrrGL.ofChar χ hχ : IrrGL (w.adicCompletion E)).1)) ≠ ⊥ ↔
      fixed (GlobalTheory.SmGL.ofChar (detChar (Fin 1) χ)) (KOne (w.adicCompletion E) (Fin 1)) ≠ ⊥ :=
    ⟨fixed_ne_bot_of_equiv e.symm _, fixed_ne_bot_of_equiv e _⟩
  rw [key, fixed_ofChar_ne_bot_iff]
  constructor
  · intro H u hu
    obtain ⟨g, hg, hgv⟩ := GlobalTheory.StepData.exists_mem_KOne (k := w.adicCompletion E) (n := Fin 1)
      (M := Matrix.of fun _ _ => (u : w.adicCompletion E)) (fun i j => by
        rw [Subsingleton.elim j i, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply]
        exact (val_lt_one_iff _).2 hu)
    have hd : Matrix.GeneralLinearGroup.det g = u := by
      ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, hgv, Matrix.det_unique, Matrix.of_apply]
    have := H g hg
    rwa [detChar_apply, hd] at this
  · intro H g hg
    rw [detChar_apply]
    exact GlobalTheory.StepData.tame_det_of_mem_KOne (fun x hx => H x ((val_lt_one_iff _).1 hx)) hg
end PositivityTheory.LocalParametersCuspidal.DZC
