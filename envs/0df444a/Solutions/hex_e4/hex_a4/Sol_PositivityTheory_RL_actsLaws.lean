-- Prove2me | solution 1 for PositivityTheory.RL.actsLaws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T05:40:50.868177+00:00
-- url     : https://prove2.me/submissions/4a3475a7-471f-470d-b618-6945070c72ab

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Theorems.hex_09.hex_77.Thm_PositivityTheory_RL_SeminormBoundRestriction_pureA_zero
import Theorems.hex_0b.hex_59.Thm_PositivityTheory_RL_SeminormBoundRestriction_eval_adm
import Theorems.hex_b4.hex_10.Thm_PositivityTheory_RL_SeminormBoundRestriction_pureA_pt
import Theorems.hex_0a.hex_cb.Thm_PositivityTheory_RL_SeminormBoundRestriction_slice_mem
import Theorems.hex_d8.hex_ba.Thm_PositivityTheory_RL_SeminormBoundRestriction_at_iff
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
open SeminormBoundRestriction
theorem solution : GlobalTheory.RealLift.ActsLaws := by
  intro F _ _ κ _ f f₁ f₂
  have aux_compact_open : ∃ U : Set (Af F), IsCompact U ∧ IsOpen U ∧ U.Nonempty := by
    have := GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F
    have he := RestrictedProduct.isOpenEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) fun _ => Valued.isOpen_valuationSubring _
    have hc : ∀ v : HeightOneSpectrum (𝓞 F), CompactSpace ((v.adicCompletionIntegers F : Set (v.adicCompletion F))) :=
      fun v => GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F v
    exact ⟨_, isCompact_range he.continuous, he.isOpen_range, ⟨_, ⟨fun v => ⟨0, zero_mem _⟩, rfl⟩⟩⟩
  have aux_SB : ∃ g ∈ SB (κ → Af F), ∃ y, g y = 1 := by
    have := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
    obtain ⟨U, hc, ho, u, hu⟩ := aux_compact_open
    let W : Set (κ → Af F) := Set.pi Set.univ fun _ => U
    have hWc : IsCompact W := isCompact_univ_pi fun _ => hc
    have hW : IsClopen W := ⟨hWc.isClosed, isOpen_set_pi Set.finite_univ fun _ _ => ho⟩
    refine ⟨W.indicator fun _ => (1 : ℂ), ⟨?_, ?_⟩, fun _ => u, ?_⟩
    · rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      by_cases hx : x ∈ W
      · filter_upwards [hW.isOpen.mem_nhds hx] with y hy
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
      · filter_upwards [hW.compl.isOpen.mem_nhds hx] with y hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
    · exact HasCompactSupport.intro hWc fun x hx => Set.indicator_of_notMem hx _
    · exact Set.indicator_of_mem (show (fun _ => u) ∈ W from fun _ _ => hu) _
  have aux_rest : ∀ (f : SInf F κ) {g : (κ → Af F) → ℂ}, g ∈ SB (κ → Af F) →
      Rest (evI F) f (fun x => g fun i => (x i).2) := by
    intro f g hg
    refine ⟨fun x z hz => ?_, Submodule.subset_span ⟨f, g, hg, rfl⟩⟩
    rw [at_iff] at hz
    refine congrArg g (funext fun i => ?_)
    show (x i).2 + (z i).2 = (x i).2
    rw [hz i, add_zero]
  have aux_eq : ∀ {f₁ f₂ : SInf F κ}, (∀ g ∈ SB (κ → Af F), ∀ x, pureA F f₁ g x = pureA F f₂ g x) →
      f₁ = f₂ := by
    intro f₁ f₂ h
    obtain ⟨g, hg, y, hy⟩ := aux_SB
    ext a
    have hh := h g hg (pt a y)
    rwa [pureA_pt, pureA_pt, hy, mul_one, mul_one] at hh
  have aux_exists : ∀ {f : SInf F κ}, f ≠ 0 → ∀ {r : (κ → AF F) → ℂ}, Rest (evI F) f r →
      ∃ g ∈ SB (κ → Af F), r = fun x => g fun i => (x i).2 := by
    intro f hf r hr
    obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
      by_contra h
      push_neg at h
      exact hf (SchwartzMap.ext h)
    have key : ∀ x : κ → AF F, r x = r (pt a fun i => (x i).2) := by
      intro x
      have h := hr.1 (pt a fun i => (x i).2) (x - pt a fun i => (x i).2)
        ((at_iff _).2 fun i => sub_self (x i).2)
      rwa [add_sub_cancel] at h
    refine ⟨(f a)⁻¹ • fun y => tens (evI F) f r (pt a y), Submodule.smul_mem _ _ (slice_mem hr.2 a),
      funext fun x => ?_⟩
    rw [key x]
    simp only [tens, evI, pt, RingEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  have aux_tens_zero : ∀ (r : (κ → AF F) → ℂ), tens (evI F) (0 : SInf F κ) r = 0 := by
    intro r
    funext x
    exact zero_mul _
  refine ⟨fun T hT h r hr x => ?_, fun T hT h r hr => ?_, fun T h₁ h₂ => ?_, fun T h₁ h₂ => ?_, fun T h₁ h₂ => ?_⟩
  · by_cases hf : f = 0
    · subst hf
      have h1 : f₁ = 0 := by
        refine aux_eq fun g hg y => ?_
        have h2 := h g hg _ (eval_adm y)
        simp only [pureA_zero, hT, map_zero] at h2
        rw [pureA_zero]
        exact h2.unique (hasDerivAt_const _ _)
      subst h1
      simp only [aux_tens_zero, hT]
      exact hasDerivAt_const _ _
    · obtain ⟨g, hg, rfl⟩ := aux_exists hf hr
      exact h g hg _ (eval_adm x)
  · by_cases hf : f = 0
    · subst hf
      have h1 : f₁ = 0 := by
        refine aux_eq fun g hg y => ?_
        have h2 := h g hg
        rw [pureA_zero, hT] at h2
        rw [pureA_zero, ← h2]
      subst h1
      rw [aux_tens_zero, hT]
    · obtain ⟨g, hg, rfl⟩ := aux_exists hf hr
      exact h g hg
  · exact aux_eq fun g hg x => (h₁ _ (aux_rest f hg) x).unique (h₂ _ (aux_rest f hg) x)
  · exact aux_eq fun g hg x => congrFun ((h₁ _ (aux_rest f hg)).symm.trans (h₂ _ (aux_rest f hg))) x
  · exact aux_eq fun g hg x => (h₁ g hg _ (eval_adm x)).unique (h₂ g hg _ (eval_adm x))
