-- Prove2me | solution 1 for PI.StdCharTRWork.stdCharTR_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:00:32.729232+00:00
-- url     : https://prove2.me/submissions/d9bb599a-8bfb-443b-bd76-5f78cd874105

import Mathlib
import Definitions.hex_cc.hex_58.Def_Formalism_PeriodIntegrals_StdCharTR
import Definitions.hex_e2.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInter
import Definitions.hex_60.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_Imports
import Definitions.hex_a5.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IntInterAlt
import Definitions.hex_f9.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerSubgroupIntersection_IsOpenIntSub
import Definitions.hex_9b.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardCharacterTrace_SumEmbeddingEqTrace
import Theorems.hex_14.hex_83.Thm_PI_StdCharTRWork_continuous_Lre
import Theorems.hex_91.hex_ed.Thm_PI_StdCharTRWork_Lre_int
import Theorems.hex_2d.hex_aa.Thm_PI_StdCharTRWork_exists_Lre_half
import Theorems.hex_e2.hex_c5.Thm_PI_GaugeCharW_extChar
import Theorems.hex_4c.hex_54.Thm_PI_GaugeCharW_intInter
import Theorems.hex_09.hex_b3.Thm_PI_GaugeCharW_isOpen_intSub
import Theorems.hex_d4.hex_fb.Thm_PI_GaugeCharW_openInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes InfinitePlace.Completion
open PI PI.StdCharTRWork
variable (F : Type) [Field F] [NumberField F]
namespace PI.StdCharTRWork
theorem _root_.solution : PI.StdCharTR.Target := by
  intro F _ _ hTR
  let mk1 : ℝ →+ AddCircle (1 : ℝ) := QuotientAddGroup.mk' _
  let g : AF F →+ AddCircle (1 : ℝ) := mk1.comp ((Lre F).comp (AddMonoidHom.fst (Ainf F) (Af F)))
  have hg : Continuous g :=
    (continuous_quotient_mk').comp ((continuous_Lre F).comp continuous_fst)
  let K : AddSubgroup (AF F) := (algebraMap F (AF F)).toAddMonoidHom.range
  have hU : IsOpen (PI.GaugeCharW.intSub F : Set (AF F)) :=
    PI.GaugeCharW.isOpen_intSub F PI.GaugeCharW.openInt
  have hKU : ∀ x ∈ K, x ∈ PI.GaugeCharW.intSub F → g x = 0 := by
    rintro _ ⟨a, rfl⟩ hx
    have hx' : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
        sndA F (algebraMap F (AF F) a) v ∈ v.adicCompletionIntegers F := hx
    obtain ⟨b, hb⟩ := PI.GaugeCharW.intInter F a (fun v => hx' v)
    obtain ⟨n, hn⟩ := Lre_int F b
    show ((Lre F (algebraMap F (Ainf F) a) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← hb, hn]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp⟩)
  obtain ⟨h, hcont, hK, hUeq⟩ := PI.GaugeCharW.extChar (AF F) K _ hU g hg hKU
  let ψ : AddChar (AF F) ℂ :=
    { toFun := fun x => ((AddCircle.toCircle (h x) : Circle) : ℂ)
      map_zero_eq_one' := by simp [AddCircle.toCircle_zero]
      map_add_eq_mul' := fun a b => by simp [map_add, AddCircle.toCircle_add] }
  have hψ : ∀ x, ψ x = ((AddCircle.toCircle (h x) : Circle) : ℂ) := fun _ => rfl
  have hpair : ∀ x : Ainf F, pairA F x 0 ∈ PI.GaugeCharW.intSub F := by
    intro x
    show ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), sndA F (pairA F x 0) v ∈ v.adicCompletionIntegers F
    intro v
    have e : sndA F (pairA F x 0) = 0 := rfl
    rw [e]
    exact zero_mem _
  have hval : ∀ x : Ainf F, ψ (pairA F x 0) =
      Complex.exp (2 * Real.pi * Complex.I * ((Lre F x : ℝ) : ℂ)) := by
    intro x
    rw [hψ, hUeq _ (hpair x)]
    show ((AddCircle.toCircle ((Lre F x : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring
  refine ⟨ψ, ⟨?_, ?_, ?_, ?_⟩, fun x => hval x⟩
  · exact continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp hcont)
  · intro x
    rw [hψ]
    first
      | exact Circle.norm_coe _
      | exact Circle.abs_coe _
      | simp [Circle.norm_coe]
  · intro a
    have e : h (algebraMap F (AF F) a) = 0 := hK _ ⟨a, rfl⟩
    rw [hψ, e, AddCircle.toCircle_zero]
    rfl
  · obtain ⟨t, ht⟩ := exists_Lre_half F
    refine ⟨pairA F t 0, ?_⟩
    rw [hval, ht]
    have e : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring]
      exact Complex.exp_pi_mul_I
    rw [e]
    norm_num
end PI.StdCharTRWork
