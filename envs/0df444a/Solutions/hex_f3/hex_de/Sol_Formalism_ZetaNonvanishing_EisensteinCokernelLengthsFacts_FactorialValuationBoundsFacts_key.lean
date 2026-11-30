-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.EisensteinCokernelLengthsFacts.FactorialValuationBoundsFacts.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:31:24.702492+00:00
-- url     : https://prove2.me/submissions/e399cb2f-84d1-4966-9a59-dd133d400145

import Definitions.hex_9c.hex_57.Def_Formalism_EisensteinCokernelLengths_CokernelLengthBoundOfLifts
import Definitions.hex_95.hex_3e.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LenBound
import Definitions.hex_b3.hex_c8.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_ToolsB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.EisensteinCokernelLengthsFacts Formalism.ZetaNonvanishing.EisensteinCokernelLengthsFacts.FactorialValuationBoundsFacts
open Formalism.WachCohomologyFacts
namespace Formalism.ZetaNonvanishing.EisensteinCokernelLengthsFacts.FactorialValuationBoundsFacts
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] (Z Z₀ I : Submodule O M)
    (hZ₀Z : Z₀ ≤ Z) :
    Module.length O (↥Z ⧸ I.comap Z.subtype) =
      Module.length O (↥Z₀ ⧸ I.comap Z₀.subtype) + Module.length O (↥Z ⧸ (Z₀ ⊔ I).comap Z.subtype) := by
  set I' := I.comap Z.subtype
  set J' := (Z₀ ⊔ I).comap Z.subtype
  set I₀ := I.comap Z₀.subtype
  have hIJ : I' ≤ J' := Submodule.comap_mono le_sup_right
  let f : ↥Z₀ →ₗ[O] ↥Z ⧸ I' := I'.mkQ ∘ₗ Submodule.inclusion hZ₀Z
  have hker : LinearMap.ker f = I₀ := by
    ext x
    simp only [f, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, I', I₀, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.coe_inclusion]
  let f' := I₀.liftQ f hker.ge
  let g := I'.mapQ J' LinearMap.id hIJ
  have hf' : Function.Injective f' := by
    rw [← LinearMap.ker_eq_bot]; exact Submodule.ker_liftQ_eq_bot _ _ _ hker.le
  have hg : Function.Surjective g := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H z => exact ⟨Submodule.Quotient.mk z, rfl⟩
  have hex : Function.Exact f' g := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H z =>
      simp only [g, Submodule.mapQ_apply, LinearMap.id_apply, Submodule.Quotient.mk_eq_zero, J',
        Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_sup]
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
        simp only [f', Submodule.liftQ_apply, f, LinearMap.coe_comp, Function.comp_apply,
          Submodule.mkQ_apply]
        rw [Submodule.Quotient.eq]
        simp only [I', Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          Submodule.coe_inclusion]
        have : (a : M) - z = -b := by rw [← hab]; abel
        rw [this]; exact I.neg_mem hb
      · rintro ⟨w, hw⟩
        induction w using Submodule.Quotient.induction_on with
        | H a =>
          simp only [f', Submodule.liftQ_apply, f, LinearMap.coe_comp, Function.comp_apply,
            Submodule.mkQ_apply] at hw
          rw [Submodule.Quotient.eq] at hw
          simp only [I', Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
            Submodule.coe_inclusion] at hw
          refine ⟨a, a.2, (z : M) - a, ?_, by abel⟩
          have := I.neg_mem hw; simpa using this
  exact Module.length_eq_add_of_exact f' g hf' hg hex
end Formalism.ZetaNonvanishing.EisensteinCokernelLengthsFacts.FactorialValuationBoundsFacts
