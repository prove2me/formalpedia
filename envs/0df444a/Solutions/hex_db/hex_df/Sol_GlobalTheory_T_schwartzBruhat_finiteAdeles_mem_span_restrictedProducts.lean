-- Prove2me | solution 1 for GlobalTheory.T.schwartzBruhat_finiteAdeles_mem_span_restrictedProducts
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:12:45.794002+00:00
-- url     : https://prove2.me/submissions/e7640570-7563-40a3-bc43-6d0ebd8bc3a9

import Mathlib
import Definitions.hex_9d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProdu
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProduStatement
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_SBSpan_IsBox_isOpen
import Theorems.hex_3f.hex_b2.Thm_GlobalTheory_SBSpan_exists_box_pi
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SBSpan_exists_nhds_add_eq
import Theorems.hex_f9.hex_bc.Thm_GlobalTheory_SBSpan_finprod_locInd
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_SBSpan_locInd_eventually
import Theorems.hex_2e.hex_64.Thm_GlobalTheory_SBSpan_locInd_mem_SB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.SBSpan
variable {F : Type} [Field F] [NumberField F]
theorem mem_span_restrictedProd : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], ∀ g ∈ SB (κ → Af F),
    g ∈ Submodule.span ℂ {p : (κ → Af F) → ℂ | ∃ φ : ∀ v : Pl F, (κ → Fv F v) → ℂ, (∀ v, φ v ∈ SB (κ → Fv F v)) ∧
      (∀ᶠ v in cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) ∧
      p = fun y => ∏ᶠ v, φ v fun i => evalV F v (y i)} := by
  intro F _ _ κ _ g hg
  classical
  obtain ⟨V, hV, hVg⟩ := exists_nhds_add_eq hg
  obtain ⟨B, hB, hBV⟩ := exists_box_pi hV
  let U : AddSubgroup (κ → Af F) :=
    { carrier := {y | ∀ i v, evalV F v (y i) ∈ B v}
      add_mem' := fun ha hb i v => by simpa only [Pi.add_apply, map_add] using add_mem (ha i v) (hb i v)
      zero_mem' := fun i v => by simpa only [Pi.zero_apply, map_zero] using zero_mem (B v)
      neg_mem' := fun ha i v => by simpa only [Pi.neg_apply, map_neg] using neg_mem (ha i v) }
  have hmemU : ∀ y, y ∈ U ↔ ∀ i v, evalV F v (y i) ∈ B v := fun y => Iff.rfl
  have hUo : IsOpen (U : Set (κ → Af F)) := by
    have : (U : Set (κ → Af F)) = ⋂ i, (fun y : κ → Af F => y i) ⁻¹' {α : Af F | ∀ v, evalV F v α ∈ B v} := by
      ext y
      simp only [SetLike.mem_coe, hmemU, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    rw [this]
    exact isOpen_iInter_of_finite fun i => hB.isOpen.preimage (continuous_apply i)
  have hinv : ∀ y, ∀ u ∈ U, g (y + u) = g y := fun y u hu => hVg y u (hBV u hu)
  haveI := QuotientAddGroup.discreteTopology hUo
  have hK : IsCompact (tsupport g) := hg.2
  have hQ : ((QuotientAddGroup.mk : (κ → Af F) → (κ → Af F) ⧸ U) '' tsupport g).Finite :=
    (show IsCompact ((QuotientAddGroup.mk : (κ → Af F) → (κ → Af F) ⧸ U) '' tsupport g) from
      hK.image continuous_quot_mk).finite_of_discrete
  have key : g = ∑ q ∈ hQ.toFinset, g q.out • fun y => ∏ᶠ v, locInd B q.out v fun i => evalV F v (y i) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, finprod_locInd hB]
    have hc : ∀ q : (κ → Af F) ⧸ U, (∀ i v, evalV F v (y i) - evalV F v (q.out i) ∈ B v) ↔
        (QuotientAddGroup.mk y : (κ → Af F) ⧸ U) = q := by
      intro q
      conv_rhs => rw [← QuotientAddGroup.out_eq' q]
      rw [QuotientAddGroup.eq, ← U.neg_mem_iff, neg_add_rev, neg_neg, neg_add_eq_sub, hmemU]
      simp only [Pi.sub_apply, map_sub]
    simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · have h1 := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk y : (κ → Af F) ⧸ U))
      rw [neg_add_eq_sub] at h1
      have := hinv (QuotientAddGroup.mk y : (κ → Af F) ⧸ U).out _ h1
      rwa [add_sub_cancel] at this
    · refine image_eq_zero_of_notMem_tsupport fun hy => h ?_
      exact hQ.mem_toFinset.2 ⟨y, hy, rfl⟩
  rw [key]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨locInd B q.out, fun v => locInd_mem_SB hB _ v, locInd_eventually hB _, rfl⟩
end GlobalTheory.SBSpan
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ], ∀ g ∈ SB (κ → Af F),
    g ∈ Submodule.span ℂ {p : (κ → Af F) → ℂ | ∃ φ : ∀ v : Pl F, (κ → Fv F v) → ℂ, (∀ v, φ v ∈ SB (κ → Fv F v)) ∧
      (∀ᶠ v in cofinite, φ v = Set.indicator {x | ∀ i, x i ∈ v.adicCompletionIntegers F} 1) ∧
      p = fun y => ∏ᶠ v, φ v fun i => evalV F v (y i)} := by
  first | exact @GlobalTheory.SBSpan.mem_span_restrictedProd | exact GlobalTheory.SBSpan.mem_span_restrictedProd | (intros; apply GlobalTheory.SBSpan.mem_span_restrictedProd <;> assumption)
