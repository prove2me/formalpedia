-- Prove2me | solution 1 for BertsekasShreve.BorelInfinite.Jbarstar_eq_expect_Jstar
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:42:13.811884+00:00
-- url     : https://prove2.me/submissions/062d8ba8-288f-48a1-9cce-37aec35175f2

import Mathlib
import Definitions.hex_7b.hex_87.Def_BertsekasShreve_BorelInfinite_Analytic
import Definitions.hex_97.hex_71.Def_BertsekasShreve_BorelInfinite_ExtArith
import Definitions.hex_24.hex_4b.Def_BertsekasShreve_BorelInfinite_Model
import Definitions.hex_9a.hex_0b.Def_BertsekasShreve_BorelInfinite_Policy
import Definitions.hex_2d.hex_66.Def_BertsekasShreve_BorelInfinite_DetModel
import Theorems.hex_55.hex_14.Thm_MeasureTheory_AnalyticSet_nullMeasurableSet
import Theorems.hex_ca.hex_45.Thm_MeasureTheory_AnalyticSet_preimage_of_continuous
import Theorems.hex_7e.hex_43.Thm_BertsekasShreve_AnalyticSelection_jankov_von_neumann
import Theorems.hex_1f.hex_43.Thm_BertsekasShreve_AnalyticSelection_analytic_universallyMeasurable
import Definitions.hex_2a.hex_b7.Def_BicausalOT_DescriptiveSetTheory_LowerSemianalytic
import Theorems.hex_1b.hex_2a.Thm_IsLowerSemianalytic_add
import Theorems.hex_e9.hex_e3.Thm_IsLowerSemianalytic_const
import Theorems.hex_65.hex_b8.Thm_IsLowerSemianalytic_comp_continuous
import Theorems.hex_75.hex_f4.Thm_lintegral_lowerSemianalytic
import Theorems.hex_d7.hex_96.Thm_ennreal_le_iff_forall_lt_add_inv
import Theorems.hex_c1.hex_30.Thm_MeasureTheory_AnalyticSet_kernel_section_gt
import Theorems.hex_6f.hex_56.Thm_WeakP_measurable_toMeasure
import Theorems.hex_eb.hex_98.Thm_aemeasurable_of_analytic_sublevels
import Theorems.hex_52.hex_ea.Thm_BertsekasShreve_AnalyticSelection_lower_semianalytic_selection

-- ===== A1 =====

open MeasureTheory ProbabilityTheory

namespace BSDev

/-- Finite intersections of sets of a countable family form a countable π-system generating the
same σ-algebra. -/
lemma exists_countable_piSystem_generating (C : Type*) [mC : MeasurableSpace C]
    [MeasurableSpace.CountablyGenerated C] :
    ∃ P : Set (Set C), P.Countable ∧ IsPiSystem P ∧ mC = MeasurableSpace.generateFrom P ∧
      ∀ s ∈ P, MeasurableSet s := by
  set G := MeasurableSpace.countableGeneratingSet C
  refine ⟨(fun t => ⋂₀ t) '' {t | t.Finite ∧ t ⊆ G}, ?_, ?_, ?_, ?_⟩
  · exact (Set.countable_ofPred_finite_subset
      (MeasurableSpace.countable_countableGeneratingSet)).image _
  · rintro _ ⟨t1, ⟨h1f, h1s⟩, rfl⟩ _ ⟨t2, ⟨h2f, h2s⟩, rfl⟩ _
    refine ⟨t1 ∪ t2, ⟨h1f.union h2f, Set.union_subset h1s h2s⟩, ?_⟩
    simp [Set.sInter_union]
  · apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := C)]
      apply MeasurableSpace.generateFrom_mono
      intro s hs
      exact ⟨{s}, ⟨Set.finite_singleton s, by simpa using hs⟩, by simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨t, ⟨htf, hts⟩, rfl⟩
      exact MeasurableSet.sInter htf.countable fun s hs =>
        MeasurableSpace.measurableSet_countableGeneratingSet (hts hs)
  · rintro _ ⟨t, ⟨htf, hts⟩, rfl⟩
    exact MeasurableSet.sInter htf.countable fun s hs =>
      MeasurableSpace.measurableSet_countableGeneratingSet (hts hs)

/-- **A1.** A family of probability measures `μ x` on a countably generated space whose
evaluations `x ↦ μ x B` are `m`-null-measurable is `m`-a.e. equal to a measurable family. -/
lemma exists_measurable_ae_eq_of_nullMeasurable {X C : Type*} [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSpace.CountablyGenerated C] (m : Measure X)
    (μ : X → Measure C) (hprob : ∀ x, IsProbabilityMeasure (μ x))
    (hμ : ∀ B, MeasurableSet B → NullMeasurable (fun x => μ x B) m) :
    ∃ μ' : X → Measure C, Measurable μ' ∧ (∀ x, IsProbabilityMeasure (μ' x)) ∧ μ =ᵐ[m] μ' := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
  · refine ⟨μ, ?_, hprob, Filter.EventuallyEq.rfl⟩
    intro s _
    have : μ ⁻¹' s = ∅ := Set.eq_empty_of_isEmpty _
    rw [this]; exact MeasurableSet.empty
  obtain ⟨P, hPc, hPpi, hPgen, hPm⟩ := exists_countable_piSystem_generating C
  have hae : ∀ s ∈ P, AEMeasurable (fun x => μ x s) m := fun s hs =>
    (hμ s (hPm s hs)).aemeasurable
  -- bad set
  set N : Set X := ⋃ s ∈ P, {x | ¬ (μ x s = (if h : s ∈ P then (hae s h).mk _ x else 0))}
  have hN : m N = 0 := by
    refine (measure_biUnion_null_iff hPc).2 fun s hs => ?_
    have := (hae s hs).ae_eq_mk
    rw [Filter.EventuallyEq, ae_iff] at this
    simpa [hs] using this
  set N' := toMeasurable m N
  have hN'm : MeasurableSet N' := measurableSet_toMeasurable _ _
  have hN'0 : m N' = 0 := by rw [measure_toMeasurable]; exact hN
  refine ⟨fun x => if x ∈ N' then μ x0 else μ x, ?_, fun x => by
    by_cases hx : x ∈ N' <;> simp [hx] <;> infer_instance, ?_⟩
  · have : ∀ x, IsProbabilityMeasure (if x ∈ N' then μ x0 else μ x) := fun x => by
      by_cases hx : x ∈ N' <;> simp [hx] <;> infer_instance
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hPgen hPpi fun s hs => ?_
    have heq : (fun x => (if x ∈ N' then μ x0 else μ x) s) =
        N'.piecewise (fun _ => μ x0 s) ((hae s hs).mk _) := by
      funext x
      by_cases hx : x ∈ N'
      · simp [hx]
      · have hxN : x ∉ N := fun h => hx (subset_toMeasurable _ _ h)
        simp only [N, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_not] at hxN
        simp [hx, Set.piecewise, hxN s hs, hs]
    rw [heq]
    exact Measurable.piecewise hN'm measurable_const (hae s hs).measurable_mk
  · refine Filter.eventuallyEq_of_mem (s := N'ᶜ) ?_ fun x hx => ?_
    · exact compl_mem_ae_iff.2 hN'0
    · exact (if_neg hx).symm

end BSDev

-- ===== A2 =====

open MeasureTheory ProbabilityTheory

namespace BSDev

open BertsekasShreve.BorelInfinite BertsekasShreve.AnalyticSelection

/-- universally measurable sets are null measurable for every finite measure -/
lemma nullMeasurableSet_of_um {X : Type*} [MeasurableSpace X] {E : Set X}
    (hE : IsUniversallyMeasurable E) (q : Measure X) [IsFiniteMeasure q] :
    NullMeasurableSet E q := by
  by_cases h0 : q Set.univ = 0
  · rw [Measure.measure_univ_eq_zero.mp h0]; exact NullMeasurableSet.of_null (by simp)
  · have hfin : q Set.univ ≠ ⊤ := measure_ne_top _ _
    set P := (q Set.univ)⁻¹ • q with hP
    haveI : IsProbabilityMeasure P := by
      constructor; simp [P, ENNReal.inv_mul_cancel h0 hfin]
    have hE' := hE P inferInstance
    refine hE'.mono_ac ?_
    have : q = (q Set.univ) • P := by
      simp [P, smul_smul, ENNReal.mul_inv_cancel h0 hfin]
    rw [this]
    exact Measure.AbsolutelyContinuous.smul_left (Measure.AbsolutelyContinuous.refl _) _

lemma nullMeasurable_of_umFun {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] {f : X → β}
    (hf : BertsekasShreve.BorelInfinite.IsUniversallyMeasurableFun f) (q : Measure X)
    [IsFiniteMeasure q] : NullMeasurable f q :=
  fun _ hB => nullMeasurableSet_of_um (hf _ hB) q

/-- the kernel `h ↦ (κ h).map (h, ·)` attached to a universally measurable kernel is a.e. equal
to a measurable one. -/
lemma ukernel_exists_measurable_ae_eq {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSpace.CountablyGenerated C] (κ : UKernel X C) (m : Measure X) [IsFiniteMeasure m] :
    ∃ κ' : Kernel X C, IsMarkovKernel κ' ∧ κ.toFun =ᵐ[m] κ' := by
  obtain ⟨μ', hμ'm, hμ'p, hae⟩ := exists_measurable_ae_eq_of_nullMeasurable m κ.toFun
    κ.isProbability (fun B hB => nullMeasurable_of_umFun (κ.univMeasurable B hB) m)
  exact ⟨⟨μ', hμ'm⟩, ⟨hμ'p⟩, hae⟩

lemma measurable_graphMap {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (κ : Kernel X C) [IsSFiniteKernel κ] :
    Measurable (fun h => (κ h).map (fun u => (h, u))) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have : (fun h => (κ h).map (fun u => (h, u)) E) = fun h => κ h (Prod.mk h ⁻¹' E) := by
    funext h; rw [Measure.map_apply measurable_prodMk_left hE]
  rw [this]; exact Kernel.measurable_kernel_prodMk_left hE

lemma UKernel.aemeasurable_graphMap {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    [MeasurableSpace.CountablyGenerated C] (κ : UKernel X C) (m : Measure X) [IsFiniteMeasure m] :
    AEMeasurable (fun h => (κ.toFun h).map (fun u => (h, u))) m := by
  obtain ⟨κ', _, hae⟩ := ukernel_exists_measurable_ae_eq κ m
  refine ⟨_, measurable_graphMap κ', ?_⟩
  filter_upwards [hae] with h hh
  rw [hh]

/-- `map` commutes with `bind`. -/
lemma map_bind_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (m : Measure α) (g : α → Measure β) (hg : AEMeasurable g m) (f : β → γ) (hf : Measurable f) :
    (m.bind g).map f = m.bind (fun a => (g a).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hg,
    Measure.bind_apply hs (show AEMeasurable (fun a => (g a).map f) m from
      (Measure.measurable_map f hf).comp_aemeasurable hg)]
  refine lintegral_congr fun a => ?_
  rw [Measure.map_apply hf hs]

lemma bind_graphMap_fst {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (m : Measure X) (μ : X → Measure C) (hμ : ∀ x, IsProbabilityMeasure (μ x))
    (hae : AEMeasurable (fun h => (μ h).map (fun u => (h, u))) m) :
    (m.bind (fun h => (μ h).map (fun u => (h, u)))).map Prod.fst = m := by
  rw [map_bind_eq _ _ hae _ measurable_fst]
  have : (fun h => ((μ h).map (fun u => (h, u))).map Prod.fst) = Measure.dirac := by
    funext h
    rw [Measure.map_map measurable_fst measurable_prodMk_left]
    have : (Prod.fst ∘ fun u => (h, u)) = fun _ : C => h := rfl
    rw [this, Measure.map_const]; simp
  rw [this]; exact Measure.bind_dirac

lemma isProbabilityMeasure_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) [IsProbabilityMeasure m] (g : α → Measure β) (hg : AEMeasurable g m)
    (hgp : ∀ a, IsProbabilityMeasure (g a)) : IsProbabilityMeasure (m.bind g) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hg]; simp

lemma measurable_snoc {α : Type*} [MeasurableSpace α] (k : ℕ) :
    Measurable (fun p : (Fin k → α) × α => (Fin.snoc (α := fun _ => α) p.1 p.2 : Fin (k + 1) → α)) := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

variable {S C W : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [MeasurableSpace W]

lemma measurable_t (M : Model S C W) : Measurable M.t := by
  haveI := M.p_markov
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hf : Measurable (fun zw : (S × C) × W => M.f (zw.1.1, zw.1.2, zw.2)) :=
    M.f_measurable.comp (by fun_prop)
  have key : (fun z => M.t z s) =
      fun z => M.p z (Prod.mk z ⁻¹' ((fun zw : (S × C) × W => M.f (zw.1.1, zw.1.2, zw.2)) ⁻¹' s)) := by
    funext z
    simp only [Model.t]
    have hz : Measurable (fun w => M.f (z.1, z.2, w)) := M.f_measurable.comp (by fun_prop)
    rw [Measure.map_apply hz hs]
    rfl
  rw [key]
  exact Kernel.measurable_kernel_prodMk_left (hf hs)

instance t_isProb (M : Model S C W) (z : S × C) : IsProbabilityMeasure (M.t z) := by
  haveI := M.p_markov
  have hf : Measurable (fun w => M.f (z.1, z.2, w)) := M.f_measurable.comp (by fun_prop)
  simp only [Model.t]
  exact Measure.isProbabilityMeasure_map hf.aemeasurable

/-- the transition step of the joint law -/
noncomputable def K1 (M : Model S C W) (k : ℕ) : Hist S C k × C → Measure (Hist S C (k + 1)) :=
  fun hu => (M.t (hu.1.2, hu.2)).map
    (fun x' => ((Fin.snoc (α := fun _ => S × C) hu.1.1 (hu.1.2, hu.2)), x'))

/-- the map `((h, u), x') ↦ (h u x')` -/
noncomputable def appendMap (k : ℕ) : (Hist S C k × C) × S → Hist S C (k + 1) :=
  fun p => ((Fin.snoc (α := fun _ => S × C) p.1.1.1 (p.1.1.2, p.1.2)), p.2)

lemma measurable_appendMap (k : ℕ) : Measurable (appendMap (S := S) (C := C) k) := by
  refine Measurable.prodMk ?_ measurable_snd
  exact (measurable_snoc k).comp (Measurable.prodMk (by fun_prop) (by fun_prop))

lemma measurable_K1 (M : Model S C W) (k : ℕ) : Measurable (K1 M k) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  haveI : IsMarkovKernel (⟨M.t, measurable_t M⟩ : Kernel (S × C) S) :=
    ⟨fun z => t_isProb M z⟩
  have : (fun hu => K1 M k hu E) = fun hu =>
      (Kernel.comap ⟨M.t, measurable_t M⟩ (fun hu : Hist S C k × C => (hu.1.2, hu.2))
        (by fun_prop)) hu (Prod.mk hu ⁻¹' (appendMap k ⁻¹' E)) := by
    funext hu
    simp only [K1, Kernel.comap_apply, Kernel.coe_mk]
    exact Measure.map_apply ((measurable_appendMap k).comp measurable_prodMk_left) hE
  rw [this]
  exact Kernel.measurable_kernel_prodMk_left (measurable_appendMap k hE)

lemma K1_snd (M : Model S C W) (k : ℕ) (m : Measure (Hist S C k × C)) :
    (m.bind (K1 M k)).map Prod.snd = (m.map (fun hu => (hu.1.2, hu.2))).bind M.t := by
  rw [map_bind_eq _ _ (measurable_K1 M k).aemeasurable _ measurable_snd]
  have h1 : (fun hu => (K1 M k hu).map Prod.snd) = fun hu : Hist S C k × C => M.t (hu.1.2, hu.2) := by
    funext hu
    simp only [K1]
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact Measure.map_id
  rw [h1]
  ext s hs
  rw [Measure.bind_apply hs (show AEMeasurable (fun hu : Hist S C k × C => M.t (hu.1.2, hu.2)) m from
      ((measurable_t M).comp (by fun_prop)).aemeasurable),
    Measure.bind_apply hs (measurable_t M).aemeasurable,
    lintegral_map (f := fun z => M.t z s) ((Measure.measurable_coe hs).comp (measurable_t M))
      (by fun_prop)]

lemma K1_isProb (M : Model S C W) (k : ℕ) (hu : Hist S C k × C) : IsProbabilityMeasure (K1 M k hu) := by
  simp only [K1]
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- the control step of the joint law -/
noncomputable def K2 {M : Model S C W} (π : M.Policy) (k : ℕ) : Hist S C k → Measure (Hist S C k × C) :=
  fun h => ((π.μ k).toFun h).map (fun u => (h, u))

lemma jointLaw_zero {M : Model S C W} (π : M.Policy) (p : Measure S) :
    π.jointLaw p 0 = (p.map (fun x : S => ((fun i : Fin 0 => i.elim0), x))).bind (K2 π 0) := rfl

lemma jointLaw_succ {M : Model S C W} (π : M.Policy) (p : Measure S) (k : ℕ) :
    π.jointLaw p (k + 1) = ((π.jointLaw p k).bind (K1 M k)).bind (K2 π (k + 1)) := rfl

lemma measurable_iota0 : Measurable (fun x : S => (((fun i : Fin 0 => i.elim0) : Fin 0 → S × C), x)) :=
  measurable_const.prodMk measurable_id

variable [MeasurableSpace.CountablyGenerated C]

lemma aemeasurable_K2 {M : Model S C W} (π : M.Policy) (k : ℕ) (m : Measure (Hist S C k))
    [IsFiniteMeasure m] : AEMeasurable (K2 π k) m :=
  UKernel.aemeasurable_graphMap (π.μ k) m

lemma bind_K2_fst {M : Model S C W} (π : M.Policy) (k : ℕ) (m : Measure (Hist S C k))
    [IsFiniteMeasure m] : (m.bind (K2 π k)).map Prod.fst = m :=
  bind_graphMap_fst m _ (π.μ k).isProbability (aemeasurable_K2 π k m)

lemma bind_K2_isProb {M : Model S C W} (π : M.Policy) (k : ℕ) (m : Measure (Hist S C k))
    [IsProbabilityMeasure m] : IsProbabilityMeasure (m.bind (K2 π k)) :=
  isProbabilityMeasure_bind m _ (aemeasurable_K2 π k m) fun h => by
    haveI := (π.μ k).isProbability h
    simp only [K2]; exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma jointLaw_isProb {M : Model S C W} (π : M.Policy) (p : Measure S) [IsProbabilityMeasure p] :
    ∀ k, IsProbabilityMeasure (π.jointLaw p k)
  | 0 => by
    rw [jointLaw_zero]
    haveI : IsProbabilityMeasure (p.map (fun x : S => ((fun i : Fin 0 => i.elim0), x))) :=
      Measure.isProbabilityMeasure_map (measurable_iota0 (C := C)).aemeasurable
    exact bind_K2_isProb π 0 _
  | k + 1 => by
    rw [jointLaw_succ]
    haveI := jointLaw_isProb π p k
    haveI : IsProbabilityMeasure ((π.jointLaw p k).bind (K1 M k)) :=
      isProbabilityMeasure_bind _ _ (measurable_K1 M k).aemeasurable (K1_isProb M k)
    exact bind_K2_isProb π (k + 1) _

lemma q_isProb {M : Model S C W} (π : M.Policy) (p : Measure S) [IsProbabilityMeasure p] (k : ℕ) :
    IsProbabilityMeasure (π.q p k) := by
  haveI := jointLaw_isProb π p k
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma q_zero_fst {M : Model S C W} (π : M.Policy) (p : Measure S) [IsProbabilityMeasure p] :
    (π.q p 0).map Prod.fst = p := by
  simp only [Model.Policy.q]
  rw [Measure.map_map measurable_fst (by fun_prop)]
  have hc : (Prod.fst ∘ fun hu : Hist S C 0 × C => (hu.1.2, hu.2)) =
      (fun h : Hist S C 0 => h.2) ∘ Prod.fst := rfl
  haveI : IsProbabilityMeasure (p.map (fun x : S => ((fun i : Fin 0 => i.elim0), x))) :=
    Measure.isProbabilityMeasure_map (measurable_iota0 (C := C)).aemeasurable
  rw [hc, ← Measure.map_map measurable_snd measurable_fst, jointLaw_zero, bind_K2_fst,
    Measure.map_map measurable_snd (measurable_iota0 (C := C))]
  exact Measure.map_id

lemma q_succ_fst {M : Model S C W} (π : M.Policy) (p : Measure S) [IsProbabilityMeasure p]
    (k : ℕ) : (π.q p (k + 1)).map Prod.fst = (π.q p k).bind M.t := by
  simp only [Model.Policy.q]
  rw [Measure.map_map measurable_fst (by fun_prop)]
  have hc : (Prod.fst ∘ fun hu : Hist S C (k + 1) × C => (hu.1.2, hu.2)) =
      (fun h : Hist S C (k + 1) => h.2) ∘ Prod.fst := rfl
  haveI := jointLaw_isProb π p k
  haveI : IsProbabilityMeasure ((π.jointLaw p k).bind (K1 M k)) :=
    isProbabilityMeasure_bind _ _ (measurable_K1 M k).aemeasurable (K1_isProb M k)
  rw [hc, ← Measure.map_map measurable_snd measurable_fst, jointLaw_succ, bind_K2_fst,
    K1_snd]

end BSDev

-- ===== B =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace BSDev

open BertsekasShreve.BorelInfinite

universe u

lemma polish_isBorelSpace (X : Type u) [TopologicalSpace X] [PolishSpace X] :
    BertsekasShreve.AnalyticSelection.IsBorelSpace X := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  exact ⟨⟨X, inferInstance, inferInstance, inferInstance, Set.univ, MeasurableSet.univ,
    ⟨(Homeomorph.Set.univ X).symm⟩⟩⟩

lemma um_of_analyticallyMeasurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (hA : ∀ A : Set X, AnalyticSet A → BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable A)
    (E : Set X) (hE : BertsekasShreve.AnalyticSelection.IsAnalyticallyMeasurable E) :
    BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable E := by
  unfold BertsekasShreve.AnalyticSelection.IsAnalyticallyMeasurable
    BertsekasShreve.AnalyticSelection.analyticSigmaAlgebra at hE
  induction hE with
  | basic s hs => exact hA s hs
  | empty => intro p _; exact nullMeasurableSet_empty
  | compl s _ ih => intro p hp; exact (ih p hp).compl
  | iUnion f _ ih => intro p hp; exact NullMeasurableSet.iUnion fun i => ih i p hp

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

lemma Γ_analytic (M : Model S C W) : AnalyticSet M.Γ := M.graph_analytic

lemma Γ_nullMeasurable (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q] :
    NullMeasurableSet M.Γ q :=
  MeasureTheory.AnalyticSet.nullMeasurableSet M.graph_analytic q

lemma U_analytic (M : Model S C W) (x : S) : AnalyticSet (M.U x) := by
  have := MeasureTheory.AnalyticSet.preimage_of_continuous M.graph_analytic
    (h := fun u : C => (x, u)) (by fun_prop)
  simpa [Set.preimage] using this

lemma U_compl_null (M : Model S C W) (x : S) (ν : Measure C) [IsProbabilityMeasure ν]
    (h : ν (M.U x) = 1) : ν (M.U x)ᶜ = 0 := by
  have hUn : NullMeasurableSet (M.U x) ν := MeasureTheory.AnalyticSet.nullMeasurableSet (U_analytic M x) ν
  rw [measure_compl₀ hUn (measure_ne_top _ _), h, measure_univ, tsub_self]

/-- A finite measure with null mass off `Γ` and total mass one gives `Γ` (outer) measure one. -/
lemma measure_Γ_eq_one (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q]
    (h : q M.Γᶜ = 0) : q M.Γ = 1 := by
  apply le_antisymm (prob_le_one)
  calc (1 : ENNReal) = q Set.univ := measure_univ.symm
    _ ≤ q M.Γ + q M.Γᶜ := by rw [← Set.union_compl_self M.Γ]; exact measure_union_le _ _
    _ = q M.Γ := by rw [h, add_zero]

lemma measure_Γ_compl (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q]
    (h : q M.Γ = 1) : q M.Γᶜ = 0 := by
  rw [measure_compl₀ (Γ_nullMeasurable M q) (measure_ne_top _ _), h, measure_univ, tsub_self]

/-- concentration on `Γ` of `(m ⊗ κ)` pushed to `S × C`. -/
lemma conc (M : Model S C W) {k : ℕ} (m : Measure (Hist S C k)) [IsFiniteMeasure m]
    (κ : Hist S C k → Measure C) (hκp : ∀ h, IsProbabilityMeasure (κ h))
    (hκU : ∀ h, κ h (M.U h.2) = 1)
    (hFa : AEMeasurable (fun h => (κ h).map (fun u => (h, u))) m) :
    ((m.bind (fun h => (κ h).map (fun u => (h, u)))).map
      (fun hu : Hist S C k × C => (hu.1.2, hu.2))) M.Γᶜ = 0 := by
  set F := fun h => (κ h).map (fun u => (h, u)) with hFdef
  have hφ : Measurable (fun hu : Hist S C k × C => (hu.1.2, hu.2)) := by fun_prop
  set φ := (fun hu : Hist S C k × C => (hu.1.2, hu.2))
  set q := (m.bind F).map φ with hq
  haveI : IsFiniteMeasure (m.bind F) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hFa]
    calc ∫⁻ a, F a Set.univ ∂m ≤ ∫⁻ _, 1 ∂m := lintegral_mono fun h => by
            haveI := hκp h
            simp only [hFdef]
            rw [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]; simp
      _ < ⊤ := by simp
  have hΓ : NullMeasurableSet M.Γᶜ q := (Γ_nullMeasurable M q).compl
  obtain ⟨G, hGsup, hGm, hGae⟩ := hΓ.exists_measurable_superset_ae_eq
  have hdiff : q (G \ M.Γᶜ) = 0 := (ae_eq_set.mp hGae).1
  set N := toMeasurable q (G \ M.Γᶜ)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNq : q N = 0 := by rw [measure_toMeasurable]; exact hdiff
  have hsub : G \ M.Γᶜ ⊆ N := subset_toMeasurable _ _
  have key : ∀ E : Set (S × C), MeasurableSet E →
      q E = ∫⁻ h, κ h {u | (h.2, u) ∈ E} ∂m := by
    intro E hE
    rw [hq, Measure.map_apply hφ hE, Measure.bind_apply (hφ hE) hFa]
    refine lintegral_congr fun h => ?_
    rw [hFdef]; dsimp only
    rw [Measure.map_apply measurable_prodMk_left (hφ hE)]
    rfl
  have hsec : ∀ h : Hist S C k, κ h (M.U h.2)ᶜ = 0 := fun h => by
    haveI := hκp h; exact U_compl_null M h.2 (κ h) (hκU h)
  have hG0 : q G = 0 := by
    rw [key G hGm]
    have : ∫⁻ h, κ h {u | (h.2, u) ∈ G} ∂m ≤ ∫⁻ h, κ h {u | (h.2, u) ∈ N} ∂m := by
      refine lintegral_mono fun h => ?_
      calc κ h {u | (h.2, u) ∈ G} ≤ κ h ((M.U h.2)ᶜ ∪ {u | (h.2, u) ∈ N}) := by
            refine measure_mono fun u hu => ?_
            by_cases hU : u ∈ M.U h.2
            · right; exact hsub ⟨hu, fun hc => hc hU⟩
            · left; exact hU
        _ ≤ κ h (M.U h.2)ᶜ + κ h {u | (h.2, u) ∈ N} := measure_union_le _ _
        _ = κ h {u | (h.2, u) ∈ N} := by rw [hsec h, zero_add]
    rw [← key N hNm, hNq] at this
    exact le_antisymm this zero_le
  exact measure_mono_null hGsup hG0

lemma q_compl_Γ (M : Model S C W) (π : M.Policy) (p : Measure S) [IsProbabilityMeasure p] (k : ℕ) :
    π.q p k M.Γᶜ = 0 := by
  cases k with
  | zero =>
    haveI : IsProbabilityMeasure (p.map (fun x : S => ((fun i : Fin 0 => i.elim0), x))) :=
      Measure.isProbabilityMeasure_map (measurable_iota0 (C := C)).aemeasurable
    exact conc M _ (π.μ 0).toFun (π.μ 0).isProbability (π.admissible 0) (aemeasurable_K2 π 0 _)
  | succ k =>
    haveI := jointLaw_isProb π p k
    haveI : IsProbabilityMeasure ((π.jointLaw p k).bind (K1 M k)) :=
      isProbabilityMeasure_bind _ _ (measurable_K1 M k).aemeasurable (K1_isProb M k)
    exact conc M ((π.jointLaw p k).bind (K1 M k)) (π.μ (k + 1)).toFun
      (π.μ (k + 1)).isProbability (π.admissible (k + 1)) (aemeasurable_K2 π (k + 1) _)

/-! ### DM-feasible sequences -/

/-- `y` is a feasible control sequence of (DM) from `p`. -/
def Feas (M : Model S C W) (p : Measure S) (y : ℕ → Measure (S × C)) : Prop :=
  y 0 ∈ M.Ubar p ∧ ∀ k, y (k + 1) ∈ M.Ubar (M.fbar (y k))

/-- cost of a control sequence of (DM) -/
noncomputable def seqCost (M : Model S C W) (y : ℕ → Measure (S × C)) : EReal :=
  bsub (∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, (M.g z.1 z.2).toENNReal ∂(y k))
       (∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂(y k))

lemma cost_eq_seqCost (M : Model S C W) (π : M.Policy) (x : S) :
    π.cost x = seqCost M (π.q (Measure.dirac x)) := rfl

lemma dcost_eq_seqCost (M : Model S C W) (π : M.DPolicy) (p : Measure S) :
    π.cost p = seqCost M (π.ctrl p) := rfl

lemma fbar_isProb (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q] :
    IsProbabilityMeasure (M.fbar q) :=
  isProbabilityMeasure_bind q _ (measurable_t M).aemeasurable (fun z => t_isProb M z)

lemma Ubar_isProb {M : Model S C W} {p : Measure S} {q : Measure (S × C)} (hq : q ∈ M.Ubar p) :
    IsProbabilityMeasure q := hq.1

lemma Ubar_p_isProb {M : Model S C W} {p : Measure S} {q : Measure (S × C)} (hq : q ∈ M.Ubar p) :
    IsProbabilityMeasure p := by
  haveI := hq.1; rw [← hq.2.2]; exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- feasible sequences consist of probability measures concentrated on `Γ` -/
lemma Feas.isProb {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)} (hy : Feas M p y) :
    ∀ k, IsProbabilityMeasure (y k)
  | 0 => hy.1.1
  | k + 1 => (hy.2 k).1

lemma Feas.compl_Γ {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)} (hy : Feas M p y)
    (k : ℕ) : y k M.Γᶜ = 0 := by
  haveI := hy.isProb k
  apply measure_Γ_compl
  cases k with
  | zero => exact hy.1.2.1
  | succ k => exact (hy.2 k).2.1

/-- the state-control laws of an SM policy form a feasible DM sequence -/
lemma q_feas [MeasurableSpace.CountablyGenerated C] (M : Model S C W) (π : M.Policy)
    (p : Measure S) [IsProbabilityMeasure p] : Feas M p (π.q p) := by
  refine ⟨⟨q_isProb π p 0, ?_, q_zero_fst π p⟩, fun k => ⟨q_isProb π p (k + 1), ?_, ?_⟩⟩
  · haveI := q_isProb π p 0
    exact measure_Γ_eq_one M _ (q_compl_Γ M π p 0)
  · haveI := q_isProb π p (k + 1)
    exact measure_Γ_eq_one M _ (q_compl_Γ M π p (k + 1))
  · exact q_succ_fst π p k

/-- a universally measurable selector of `Γ` -/
lemma exists_um_selector (M : Model S C W) :
    ∃ σ : S → C, (∀ x, σ x ∈ M.U x) ∧
      ∀ B : Set C, MeasurableSet B →
        BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable (σ ⁻¹' B) := by
  haveI := polish_isBorelSpace S
  haveI := polish_isBorelSpace C
  obtain ⟨φ, hφm, hφ⟩ :=
    BertsekasShreve.AnalyticSelection.jankov_von_neumann (X := S) (Y := C) _ M.graph_analytic
  have hmem : ∀ x : S, x ∈ Prod.fst '' {z : S × C | z.2 ∈ M.U z.1} := by
    intro x
    obtain ⟨u, hu⟩ := M.U_nonempty x
    exact ⟨(x, u), hu, rfl⟩
  refine ⟨fun x => φ ⟨x, hmem x⟩, fun x => hφ ⟨x, hmem x⟩, fun B hB => ?_⟩
  have h1 := hφm.2 B hB
  have h2 : Subtype.val '' (φ ⁻¹' B) = (fun x => φ ⟨x, hmem x⟩) ⁻¹' B := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨⟨x, hmem x⟩, hx, rfl⟩
  rw [← h2]
  exact um_of_analyticallyMeasurable
    (fun A hA => BertsekasShreve.AnalyticSelection.analytic_universallyMeasurable A hA) _ h1

lemma aemeasurable_of_um [MeasurableSpace.CountablyGenerated C] {X : Type*} [MeasurableSpace X]
    (σ : X → C) (hσ : ∀ B : Set C, MeasurableSet B →
        BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable (σ ⁻¹' B))
    (m : Measure X) [IsFiniteMeasure m] : AEMeasurable σ m :=
  NullMeasurable.aemeasurable fun B hB => nullMeasurableSet_of_um (hσ B hB) m

/-- `Ū(p)` is nonempty for every probability measure `p`. -/
lemma Ubar_nonempty [MeasurableSpace.CountablyGenerated C] (M : Model S C W) (p : Measure S)
    [IsProbabilityMeasure p] : (M.Ubar p).Nonempty := by
  obtain ⟨σ, hσU, hσm⟩ := exists_um_selector M
  have hσa : AEMeasurable σ p := aemeasurable_of_um σ hσm p
  have hf : AEMeasurable (fun x => (x, σ x)) p := aemeasurable_id.prodMk hσa
  refine ⟨p.map (fun x => (x, σ x)), Measure.isProbabilityMeasure_map hf, ?_, ?_⟩
  · haveI : IsProbabilityMeasure (p.map (fun x => (x, σ x))) := Measure.isProbabilityMeasure_map hf
    apply le_antisymm prob_le_one
    calc (1 : ENNReal) = p Set.univ := measure_univ.symm
      _ = p ((fun x => (x, σ x)) ⁻¹' M.Γ) := by
          congr 1; ext x; simp [Model.Γ, hσU x]
      _ ≤ _ := Measure.le_map_apply hf _
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hf]
    exact Measure.map_id

open Classical in
/-- a default element of `Ū(p)` -/
noncomputable def dflt (M : Model S C W) (p : Measure S) : Measure (S × C) :=
  if h : IsProbabilityMeasure p then (Ubar_nonempty M p).some else 0

lemma dflt_mem (M : Model S C W) (p : Measure S) [h : IsProbabilityMeasure p] :
    dflt M p ∈ M.Ubar p := by
  rw [dflt, dif_pos h]; exact (Ubar_nonempty M p).some_mem

/-- the states along a feasible sequence -/
noncomputable def feasState (M : Model S C W) (p : Measure S) (y : ℕ → Measure (S × C)) :
    ℕ → Measure S
  | 0 => p
  | k + 1 => M.fbar (y k)

lemma Feas.mem {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)} (hy : Feas M p y) :
    ∀ k, y k ∈ M.Ubar (feasState M p y k)
  | 0 => hy.1
  | k + 1 => hy.2 k

open Classical in
/-- the DM policy following a feasible sequence -/
noncomputable def Feas.toDPolicy {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) : M.DPolicy where
  μ k p' := if p' = feasState M p y k then y k else dflt M p'
  admissible k p' hp' := by
    by_cases h : p' = feasState M p y k
    · simp only [h, if_true]; exact hy.mem k
    · simp only [h, if_false]; exact dflt_mem M p'

lemma Feas.toDPolicy_ctrl {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) : hy.toDPolicy.ctrl p = y := by
  have hs : ∀ k, hy.toDPolicy.state p k = feasState M p y k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show M.fbar (hy.toDPolicy.μ k (hy.toDPolicy.state p k)) = M.fbar (y k)
      rw [ih]
      simp [Feas.toDPolicy]
  funext k
  show hy.toDPolicy.μ k (hy.toDPolicy.state p k) = y k
  rw [hs k]
  simp [Feas.toDPolicy]

lemma DPolicy.feas (M : Model S C W) (π : M.DPolicy) (p : Measure S) [IsProbabilityMeasure p] :
    Feas M p (π.ctrl p) := by
  have hst : ∀ k, IsProbabilityMeasure (π.state p k) ∧ π.ctrl p k ∈ M.Ubar (π.state p k) := by
    intro k
    induction k with
    | zero => exact ⟨‹_›, π.admissible 0 p ‹_›⟩
    | succ k ih =>
      haveI := ih.2.1
      haveI : IsProbabilityMeasure (π.state p (k + 1)) := fbar_isProb M (π.ctrl p k)
      exact ⟨this, π.admissible (k + 1) _ this⟩
  exact ⟨(hst 0).2, fun k => (hst (k + 1)).2⟩

lemma Jbarstar_eq_iInf (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p] :
    M.Jbarstar p = ⨅ (y : ℕ → Measure (S × C)) (_ : Feas M p y), seqCost M y := by
  apply le_antisymm
  · refine le_iInf₂ fun y hy => ?_
    rw [← hy.toDPolicy_ctrl]
    exact iInf_le _ hy.toDPolicy
  · refine le_iInf fun π => ?_
    exact iInf₂_le (π.ctrl p) (DPolicy.feas M π p)

lemma Jbarstar_dirac_le_Jstar (M : Model S C W) (x : S) :
    M.Jbarstar (Measure.dirac x) ≤ M.Jstar x := by
  rw [Jbarstar_eq_iInf]
  refine le_iInf fun π => ?_
  rw [cost_eq_seqCost]
  exact iInf₂_le _ (q_feas M π _)

end BSDev

-- ===== C =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace BSDev

open BertsekasShreve.BorelInfinite

lemma bind_graph_eq_compProd {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (m : Measure X) [SFinite m] (κ : Kernel X C) [IsSFiniteKernel κ] :
    m.bind (fun x => (κ x).map (fun u => (x, u))) = m ⊗ₘ κ := by
  ext E hE
  rw [Measure.bind_apply hE (measurable_graphMap κ).aemeasurable, Measure.compProd_apply hE]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply measurable_prodMk_left hE]

lemma bind_comp_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (m : Measure α) (f : α → β) (hf : Measurable f) (G : β → Measure γ)
    (hG : AEMeasurable G (m.map f)) : m.bind (G ∘ f) = (m.map f).bind G := by
  simp only [Measure.bind]
  rw [AEMeasurable.map_map_of_aemeasurable hG hf.aemeasurable]

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

/-- the Markov policy `(ν₀, ν₁, …)` -/
def markovPolicy (M : Model S C W) (ν : ℕ → UKernel S C)
    (hadm : ∀ k x, (ν k).toFun x (M.U x) = 1) : M.Policy where
  μ := fun k =>
    { toFun := fun h => (ν k).toFun h.2
      isProbability := fun h => (ν k).isProbability h.2
      univMeasurable := fun B hB => by
        intro A hA
        have h := (ν k).univMeasurable B hB A hA
        intro P hP
        have hm : Measurable (fun h : Hist S C k => h.2) := measurable_snd
        have := (h (P.map (fun h : Hist S C k => h.2))
          (Measure.isProbabilityMeasure_map hm.aemeasurable))
        exact this.preimage ⟨hm, Measure.AbsolutelyContinuous.rfl⟩ }
  admissible := fun k h => hadm k h.2

/-- graph map of a universally measurable kernel -/
noncomputable def gr (ν : UKernel S C) : S → Measure (S × C) :=
  fun x => (ν.toFun x).map (fun u => (x, u))

lemma aemeasurable_gr (ν : UKernel S C) (m : Measure S) [IsFiniteMeasure m] :
    AEMeasurable (gr ν) m := UKernel.aemeasurable_graphMap ν m

lemma markov_q_zero (M : Model S C W) (ν : ℕ → UKernel S C) (hadm : ∀ k x, (ν k).toFun x (M.U x) = 1)
    (p : Measure S) [IsProbabilityMeasure p] :
    (markovPolicy M ν hadm).q p 0 = p.bind (gr (ν 0)) := by
  set π := markovPolicy M ν hadm
  haveI : IsProbabilityMeasure (p.map (fun x : S => ((fun i : Fin 0 => i.elim0), x))) :=
    Measure.isProbabilityMeasure_map (measurable_iota0 (C := C)).aemeasurable
  show (π.jointLaw p 0).map _ = _
  rw [jointLaw_zero, map_bind_eq _ _ (aemeasurable_K2 π 0 _) _ (by fun_prop)]
  have : (fun h : Hist S C 0 => (K2 π 0 h).map (fun hu : Hist S C 0 × C => (hu.1.2, hu.2))) =
      gr (ν 0) ∘ (fun h : Hist S C 0 => h.2) := by
    funext h
    simp only [K2, gr, Function.comp]
    rw [Measure.map_map (by fun_prop) measurable_prodMk_left]
    rfl
  rw [this, bind_comp_map _ _ measurable_snd _ ?_]
  · rw [Measure.map_map measurable_snd (measurable_iota0 (C := C))]
    have hid : (Prod.snd ∘ fun x : S => (((fun i : Fin 0 => i.elim0) : Fin 0 → S × C), x)) = id := rfl
    rw [hid, Measure.map_id]
  · haveI : IsProbabilityMeasure ((p.map (fun x : S => ((fun i : Fin 0 => i.elim0), x))).map
        (fun h : Hist S C 0 => h.2)) := Measure.isProbabilityMeasure_map (by fun_prop)
    exact aemeasurable_gr _ _

lemma markov_q_succ (M : Model S C W) (ν : ℕ → UKernel S C) (hadm : ∀ k x, (ν k).toFun x (M.U x) = 1)
    (p : Measure S) [IsProbabilityMeasure p] (k : ℕ) :
    (markovPolicy M ν hadm).q p (k + 1) = (((markovPolicy M ν hadm).q p k).bind M.t).bind
      (gr (ν (k + 1))) := by
  set π := markovPolicy M ν hadm
  haveI := jointLaw_isProb π p k
  haveI : IsProbabilityMeasure ((π.jointLaw p k).bind (K1 M k)) :=
    isProbabilityMeasure_bind _ _ (measurable_K1 M k).aemeasurable (K1_isProb M k)
  show (π.jointLaw p (k + 1)).map _ = _
  rw [jointLaw_succ, map_bind_eq _ _ (aemeasurable_K2 π (k + 1) _) _ (by fun_prop)]
  have : (fun h : Hist S C (k + 1) =>
      (K2 π (k + 1) h).map (fun hu : Hist S C (k + 1) × C => (hu.1.2, hu.2))) =
      gr (ν (k + 1)) ∘ (fun h : Hist S C (k + 1) => h.2) := by
    funext h
    simp only [K2, gr, Function.comp]
    rw [Measure.map_map (by fun_prop) measurable_prodMk_left]
    rfl
  rw [this, bind_comp_map _ _ measurable_snd _ ?_]
  · rw [K1_snd]; rfl
  · haveI : IsProbabilityMeasure (((π.jointLaw p k).bind (K1 M k)).map
        (fun h : Hist S C (k + 1) => h.2)) := Measure.isProbabilityMeasure_map (by fun_prop)
    exact aemeasurable_gr _ _

lemma um_union {X : Type*} [MeasurableSpace X] {G E1 E2 : Set X} (hG : MeasurableSet G)
    (h1 : MeasurableSet E1) (h2 : BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable E2) :
    BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable ((G ∩ E1) ∪ (Gᶜ ∩ E2)) := by
  intro P hP
  exact ((hG.inter h1).nullMeasurableSet).union (hG.compl.nullMeasurableSet.inter (h2 P hP))

lemma um_dirac_comp {X : Type*} [MeasurableSpace X] (σ : X → C)
    (hσ : ∀ B : Set C, MeasurableSet B →
        BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable (σ ⁻¹' B))
    (B : Set C) (hB : MeasurableSet B) (A : Set ENNReal) :
    BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable
      ((fun x => Measure.dirac (σ x) B) ⁻¹' A) := by
  have hset : (fun x => Measure.dirac (σ x) B) ⁻¹' A =
      {x | (B.indicator (fun _ => (1 : ENNReal)) (σ x)) ∈ A} := by
    ext x; simp [Measure.dirac_apply' _ hB]; rfl
  rw [hset]
  by_cases h1 : (1 : ENNReal) ∈ A <;> by_cases h0 : (0 : ENNReal) ∈ A
  · have : {x | (B.indicator (fun _ => (1 : ENNReal)) (σ x)) ∈ A} = Set.univ := by
      ext x; by_cases hx : σ x ∈ B <;> simp [Set.indicator, hx, h1, h0]
    rw [this]; intro p _; exact nullMeasurableSet_univ
  · have : {x | (B.indicator (fun _ => (1 : ENNReal)) (σ x)) ∈ A} = σ ⁻¹' B := by
      ext x; by_cases hx : σ x ∈ B <;> simp [Set.indicator, hx, h1, h0]
    rw [this]; exact hσ B hB
  · have : {x | (B.indicator (fun _ => (1 : ENNReal)) (σ x)) ∈ A} = (σ ⁻¹' B)ᶜ := by
      ext x; by_cases hx : σ x ∈ B <;> simp [Set.indicator, hx, h1, h0]
    rw [this]; intro p hp; exact (hσ B hB p hp).compl
  · have : {x | (B.indicator (fun _ => (1 : ENNReal)) (σ x)) ∈ A} = ∅ := by
      ext x; by_cases hx : σ x ∈ B <;> simp [Set.indicator, hx, h1, h0]
    rw [this]; intro p _; exact nullMeasurableSet_empty

/-- Fixing a disintegration kernel on a null set to make it admissible everywhere. -/
lemma exists_fix (M : Model S C W) (s : Measure S) [IsProbabilityMeasure s] (κ : Kernel S C)
    [IsMarkovKernel κ] (h : (s ⊗ₘ κ) M.Γ = 1) :
    ∃ (ν : UKernel S C) (G : Set S), MeasurableSet G ∧ s Gᶜ = 0 ∧
      (∀ x ∈ G, ν.toFun x = κ x) ∧ ∀ x, ν.toFun x (M.U x) = 1 := by
  classical
  obtain ⟨B, hBΓ, hBm, hBae⟩ := (Γ_nullMeasurable M (s ⊗ₘ κ)).exists_measurable_subset_ae_eq
  have hB1 : (s ⊗ₘ κ) B = 1 := by rw [measure_congr hBae, h]
  set f : S → ENNReal := fun x => κ x (Prod.mk x ⁻¹' B)
  have hfm : Measurable f := Kernel.measurable_kernel_prodMk_left hBm
  have hf1 : ∀ x, f x ≤ 1 := fun x => prob_le_one
  have hint : ∫⁻ x, f x ∂s = 1 := by rw [← Measure.compProd_apply hBm]; exact hB1
  have hae : f =ᵐ[s] fun _ => 1 := by
    refine ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hf1) (by simp [hint])
      aemeasurable_const ?_
    simp [hint]
  set G := {x | f x = 1}
  have hGm : MeasurableSet G := hfm (measurableSet_singleton 1)
  have hG0 : s Gᶜ = 0 := by
    have := ae_iff.1 hae
    convert this using 2
    ext x; simp [G]
  obtain ⟨σ, hσU, hσm⟩ := exists_um_selector M
  refine ⟨⟨fun x => if x ∈ G then κ x else Measure.dirac (σ x), fun x => by
      by_cases hx : x ∈ G <;> simp [hx] <;> infer_instance, fun B' hB' A hA => ?_⟩,
    G, hGm, hG0, fun x hx => by simp [hx], fun x => ?_⟩
  · have : (fun x => (if x ∈ G then κ x else Measure.dirac (σ x)) B') ⁻¹' A =
        (G ∩ (fun x => κ x B') ⁻¹' A) ∪ (Gᶜ ∩ (fun x => Measure.dirac (σ x) B') ⁻¹' A) := by
      ext x; by_cases hx : x ∈ G <;> simp [hx]
    rw [this]
    exact um_union hGm (Kernel.measurable_coe κ hB' hA) (um_dirac_comp σ hσm B' hB' A)
  · by_cases hx : x ∈ G
    · simp only [hx, if_true]
      apply le_antisymm prob_le_one
      have : (1 : ENNReal) = f x := hx.symm
      rw [this]
      exact measure_mono fun u hu => hBΓ hu
    · simp only [hx, if_false]
      exact Measure.dirac_apply_of_mem (hσU x)

lemma feasState_isProb {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) (k : ℕ) : IsProbabilityMeasure (feasState M p y k) :=
  Ubar_p_isProb (hy.mem k)

/-- disintegration kernel of the `k`-th law of a feasible sequence -/
noncomputable def Feas.κ {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) [Nonempty C] (k : ℕ) : Kernel S C :=
  haveI := hy.isProb k; (y k).condKernel

instance Feas.κ_markov {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) [Nonempty C] (k : ℕ) : IsMarkovKernel (hy.κ k) := by
  unfold Feas.κ; infer_instance

lemma Feas.disintegrate {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) (k : ℕ) [Nonempty C] :
    feasState M p y k ⊗ₘ hy.κ k = y k := by
  haveI := hy.isProb k
  have h := Measure.disintegrate (y k) (y k).condKernel
  rw [Measure.fst, (hy.mem k).2.2] at h
  exact h

/-- data attached to a feasible sequence: disintegration kernels and their admissible fixes -/
lemma Feas.exists_kernels {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) [Nonempty C] :
    ∃ (ν : ℕ → UKernel S C) (G : ℕ → Set S),
      (∀ k x, (ν k).toFun x (M.U x) = 1) ∧ (∀ k, MeasurableSet (G k)) ∧
      (∀ k, feasState M p y k (G k)ᶜ = 0) ∧
      (∀ k, ∀ x ∈ G k, (ν k).toFun x = hy.κ k x) := by
  have hex : ∀ k, ∃ (ν : UKernel S C) (G : Set S), MeasurableSet G ∧
      feasState M p y k Gᶜ = 0 ∧ (∀ x ∈ G, ν.toFun x = hy.κ k x) ∧
      ∀ x, ν.toFun x (M.U x) = 1 := fun k => by
    haveI := feasState_isProb hy k
    have h1 : (feasState M p y k ⊗ₘ hy.κ k) M.Γ = 1 := by
      rw [hy.disintegrate k]
      cases k with
      | zero => exact hy.1.2.1
      | succ k => exact (hy.2 k).2.1
    exact exists_fix M (feasState M p y k) (hy.κ k) h1
  choose ν G hGm hG0 hνκ hadm using hex
  exact ⟨ν, G, hadm, hGm, hG0, hνκ⟩

lemma ae_eq_gr (ν : UKernel S C) (κ : Kernel S C) (G : Set S)
    (hνκ : ∀ x ∈ G, ν.toFun x = κ x) (s : Measure S) (hs : s Gᶜ = 0) :
    gr ν =ᵐ[s] fun x => (κ x).map (fun u => (x, u)) := by
  have : ∀ᵐ x ∂s, x ∈ G := by rw [ae_iff]; exact hs
  filter_upwards [this] with x hx
  simp only [gr, hνκ x hx]

/-- every feasible DM sequence is the sequence of state-control laws of a Markov SM policy -/
theorem Feas.exists_markov {M : Model S C W} {p : Measure S} [IsProbabilityMeasure p]
    {y : ℕ → Measure (S × C)} (hy : Feas M p y) :
    ∃ π : M.Policy, π.q p = y := by
  haveI := hy.isProb 0
  haveI : Nonempty (S × C) := nonempty_of_isProbabilityMeasure (y 0)
  haveI : Nonempty C := ⟨(Classical.arbitrary (S × C)).2⟩
  obtain ⟨ν, G, hadm, hGm, hG0, hνκ⟩ := hy.exists_kernels
  refine ⟨markovPolicy M ν hadm, ?_⟩
  funext k
  induction k with
  | zero =>
    rw [markov_q_zero]
    haveI := hy.isProb 0
    rw [Measure.bind_congr_right (ae_eq_gr (ν 0) _ (G 0) (hνκ 0) p (hG0 0)),
      bind_graph_eq_compProd]
    exact hy.disintegrate 0
  | succ k ih =>
    rw [markov_q_succ, ih]
    haveI := hy.isProb (k + 1)
    haveI := feasState_isProb hy (k + 1)
    have hs : (y k).bind M.t = feasState M p y (k + 1) := rfl
    rw [hs, Measure.bind_congr_right (ae_eq_gr (ν (k + 1)) _ (G (k + 1)) (hνκ (k + 1))
      _ (hG0 (k + 1))), bind_graph_eq_compProd]
    exact hy.disintegrate (k + 1)

theorem Jstar_le_seqCost (M : Model S C W) (x : S) {y : ℕ → Measure (S × C)}
    (hy : Feas M (Measure.dirac x) y) : M.Jstar x ≤ seqCost M y := by
  obtain ⟨π, hπ⟩ := hy.exists_markov
  rw [← hπ, ← cost_eq_seqCost]
  exact iInf_le _ π

theorem Jstar_eq_Jbarstar_dirac (M : Model S C W) (x : S) :
    M.Jstar x = M.Jbarstar (Measure.dirac x) := by
  apply le_antisymm
  · rw [Jbarstar_eq_iInf]
    exact le_iInf₂ fun y hy => Jstar_le_seqCost M x hy
  · exact Jbarstar_dirac_le_Jstar M x

end BSDev

-- ===== D =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace BSDev

open BertsekasShreve.BorelInfinite

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

/-! ### Measurability of the one-stage cost -/

lemma Γ_lt_eq_image (M : Model S C W) (r : ℝ) :
    {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < (r : EReal)} =
      Subtype.val '' {z : {z : S × C | z.2 ∈ M.U z.1} | M.g z.1.1 z.1.2 < (r : EReal)} := by
  ext z; constructor
  · rintro ⟨hz, hlt⟩; exact ⟨⟨z, hz⟩, hlt, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩

lemma Γ_lt_analytic (M : Model S C W) (r : ℝ) :
    AnalyticSet {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < (r : EReal)} := by
  rw [Γ_lt_eq_image]; exact M.g_lowerSemianalytic.2 r

lemma Γ_lt_nullMeasurable (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q] (c : EReal) :
    NullMeasurableSet {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < c} q := by
  induction c using EReal.rec with
  | bot => simp
  | coe r => exact MeasureTheory.AnalyticSet.nullMeasurableSet (Γ_lt_analytic M r) q
  | top =>
    have : {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ⊤} =
        ⋃ n : ℕ, {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ((n : ℝ) : EReal)} := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hz, hlt⟩
        induction h : M.g z.1 z.2 using EReal.rec with
        | bot => exact ⟨0, hz, EReal.bot_lt_coe _⟩
        | top => rw [h] at hlt; exact absurd hlt (lt_irrefl _)
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          exact ⟨n, hz, by exact_mod_cast hn⟩
      · rintro ⟨n, hz, hlt⟩; exact ⟨hz, hlt.trans (EReal.coe_lt_top _)⟩
    rw [this]
    exact NullMeasurableSet.iUnion fun n =>
      MeasureTheory.AnalyticSet.nullMeasurableSet (Γ_lt_analytic M n) q

open Classical in
/-- `g` set to `0` off `Γ` -/
noncomputable def ghat (M : Model S C W) (z : S × C) : EReal := if z ∈ M.Γ then M.g z.1 z.2 else 0

lemma ghat_nullMeasurable (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q] :
    NullMeasurable (ghat M) q := by
  refine measurable_of_Iio (δ := NullMeasurableSpace (S × C) q) fun c => ?_
  change NullMeasurableSet (ghat M ⁻¹' Set.Iio c) q
  have : ghat M ⁻¹' Set.Iio c = {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < c} ∪
      (M.Γᶜ ∩ {_z | (0 : EReal) < c}) := by
    ext z; by_cases hz : z ∈ M.Γ <;> simp [ghat, hz]
  rw [this]
  refine (Γ_lt_nullMeasurable M q c).union ((Γ_nullMeasurable M q).compl.inter ?_)
  by_cases h : (0 : EReal) < c
  · simp [h]
  · simp [h]

lemma ghat_ae_eq (M : Model S C W) (q : Measure (S × C)) (hq : q M.Γᶜ = 0) :
    ghat M =ᵐ[q] fun z => M.g z.1 z.2 := by
  have : ∀ᵐ z ∂q, z ∈ M.Γ := by rw [ae_iff]; exact hq
  filter_upwards [this] with z hz
  simp [ghat, hz]

lemma aemeasurable_gpos (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q]
    (hq : q M.Γᶜ = 0) : AEMeasurable (fun z => (M.g z.1 z.2).toENNReal) q := by
  have h1 : AEMeasurable (fun z => (ghat M z).toENNReal) q :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable (ghat_nullMeasurable M q).aemeasurable
  refine h1.congr ?_
  filter_upwards [ghat_ae_eq M q hq] with z hz
  rw [hz]

lemma aemeasurable_gneg (M : Model S C W) (q : Measure (S × C)) [IsFiniteMeasure q]
    (hq : q M.Γᶜ = 0) : AEMeasurable (fun z => (-(M.g z.1 z.2)).toENNReal) q := by
  have h1 : AEMeasurable (fun z => (-(ghat M z)).toENNReal) q :=
    EReal.continuous_toENNReal.measurable.comp_aemeasurable
      (measurable_neg.comp_aemeasurable (ghat_nullMeasurable M q).aemeasurable)
  refine h1.congr ?_
  filter_upwards [ghat_ae_eq M q hq] with z hz
  simp only [hz]

/-! ### Integration against a mixture -/

/-- `∫ h d(p.bind K) = ∫∫ h dK x dp` for `h` a.e.-measurable for the mixture. -/
lemma lintegral_bind_ae {X β : Type*} [MeasurableSpace X] [MeasurableSpace β] (p : Measure X)
    (K : X → Measure β) (hK : Measurable K) (h : β → ENNReal) (hh : AEMeasurable h (p.bind K)) :
    ∫⁻ z, h z ∂(p.bind K) = ∫⁻ x, ∫⁻ z, h z ∂(K x) ∂p ∧
      AEMeasurable (fun x => ∫⁻ z, h z ∂(K x)) p := by
  obtain ⟨h', hh'm, hhh'⟩ := hh
  -- measurable null set containing the disagreement set
  obtain ⟨N, hNsub, hNm, hN0⟩ : ∃ N, {z | h z ≠ h' z} ⊆ N ∧ MeasurableSet N ∧ p.bind K N = 0 :=
    ⟨toMeasurable _ _, subset_toMeasurable _ _, measurableSet_toMeasurable _ _,
      by rw [measure_toMeasurable]; exact ae_iff.1 hhh'⟩
  have hae : ∀ᵐ x ∂p, K x N = 0 := by
    rw [Measure.bind_apply hNm hK.aemeasurable] at hN0
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hNm).comp hK)).1 hN0
  have hin : ∀ᵐ x ∂p, ∫⁻ z, h z ∂(K x) = ∫⁻ z, h' z ∂(K x) := by
    filter_upwards [hae] with x hx
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null hNsub hx
  refine ⟨?_, ⟨_, (Measure.measurable_lintegral hh'm).comp hK, hin⟩⟩
  rw [lintegral_congr_ae hhh', Measure.lintegral_bind hK.aemeasurable hh'm.aemeasurable]
  exact (lintegral_congr_ae hin).symm

lemma mix_compl_Γ (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p]
    (K : S → Measure (S × C)) (hK : Measurable K) (hKp : ∀ x, IsProbabilityMeasure (K x))
    (hKΓ : ∀ᵐ x ∂p, K x M.Γᶜ = 0) : p.bind K M.Γᶜ = 0 := by
  haveI : IsProbabilityMeasure (p.bind K) := isProbabilityMeasure_bind p K hK.aemeasurable hKp
  obtain ⟨T, hTsub, hTm, hTae⟩ :=
    (Γ_nullMeasurable M (p.bind K)).compl.exists_measurable_subset_ae_eq
  rw [← measure_congr hTae, Measure.bind_apply hTm hK.aemeasurable]
  refine (lintegral_eq_zero_iff ((Measure.measurable_coe hTm).comp hK)).2 ?_
  filter_upwards [hKΓ] with x hx
  exact measure_mono_null hTsub hx

/-! ### Arithmetic of `bsub` and `expect` -/

lemma toENNReal_coe_sub (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    ((a : EReal) - (b : EReal)).toENNReal = a - b := by
  lift a to NNReal using ha; lift b to NNReal using hb
  have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
  rw [e, e, ← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_sub _ (by positivity)]
  simp

lemma neg_coe_nonpos (a : ENNReal) : -(a : EReal) ≤ 0 := by
  rw [EReal.neg_le]; simpa using EReal.coe_ennreal_nonneg a

lemma bsub_zero' (X : ENNReal) : bsub X 0 = (X : EReal) := by
  unfold bsub; split_ifs with h
  · simp [h]
  · simp

lemma zero_bsub' (Y : ENNReal) : bsub 0 Y = -(Y : EReal) := by
  unfold bsub; simp

lemma expect_congr_ae {X : Type*} [MeasurableSpace X] (p : Measure X) {F G : X → EReal}
    (h : F =ᵐ[p] G) : DupacovaWets.Consistency.expect p F = DupacovaWets.Consistency.expect p G := by
  unfold DupacovaWets.Consistency.expect
  have h1 : (fun x => (F x).toENNReal) =ᵐ[p] fun x => (G x).toENNReal :=
    h.mono fun x hx => by simp only [hx]
  have h2 : (fun x => (-F x).toENNReal) =ᵐ[p] fun x => (-G x).toENNReal :=
    h.mono fun x hx => by simp only [hx]
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2]

lemma expect_coe {X : Type*} [MeasurableSpace X] (p : Measure X) (A : X → ENNReal) :
    DupacovaWets.Consistency.expect p (fun x => (A x : EReal)) = ((∫⁻ x, A x ∂p : ENNReal) : EReal) := by
  unfold DupacovaWets.Consistency.expect
  simp only [EReal.toENNReal_coe]
  have : ∀ x, (-(A x : EReal)).toENNReal = 0 := fun x =>
    EReal.toENNReal_of_nonpos (neg_coe_nonpos _)
  simp only [this, lintegral_zero, EReal.coe_ennreal_zero, sub_zero]
  split_ifs with h
  · simp [h]
  · rfl

lemma expect_neg_coe {X : Type*} [MeasurableSpace X] (p : Measure X) (B : X → ENNReal) :
    DupacovaWets.Consistency.expect p (fun x => -(B x : EReal)) =
      -((∫⁻ x, B x ∂p : ENNReal) : EReal) := by
  unfold DupacovaWets.Consistency.expect
  have : ∀ x, (-(B x : EReal)).toENNReal = 0 := fun x =>
    EReal.toENNReal_of_nonpos (neg_coe_nonpos _)
  simp only [this, lintegral_zero, neg_neg, EReal.toENNReal_coe, ENNReal.zero_ne_top, if_false,
    EReal.coe_ennreal_zero, zero_sub]

lemma ereal_sub_eq_of_add_eq {a b u v : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hu : u ≠ ⊤)
    (hv : v ≠ ⊤) (h : a + v = u + b) : (a : EReal) - (u : EReal) = (b : EReal) - (v : EReal) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  lift u to NNReal using hu; lift v to NNReal using hv
  have h' : (a : ℝ) + v = u + b := by exact_mod_cast h
  have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
  rw [e, e, e, e, ← EReal.coe_sub, ← EReal.coe_sub]
  congr 1; linarith

lemma bsub_lintegral_eq_expect {X : Type*} [MeasurableSpace X] (p : Measure X)
    [IsProbabilityMeasure p] (A B : X → ENNReal) (hA : AEMeasurable A p) (hB : AEMeasurable B p)
    (hcase : (∀ᵐ x ∂p, B x = 0) ∨ (∀ᵐ x ∂p, A x = 0) ∨
      (∃ c : ENNReal, c ≠ ⊤ ∧ ∀ᵐ x ∂p, A x ≤ c ∧ B x ≤ c)) :
    bsub (∫⁻ x, A x ∂p) (∫⁻ x, B x ∂p) =
      DupacovaWets.Consistency.expect p (fun x => bsub (A x) (B x)) := by
  rcases hcase with hP | hN | ⟨c, hc, hD⟩
  · have h0 : ∫⁻ x, B x ∂p = 0 := by rw [lintegral_congr_ae hP]; simp
    rw [h0, bsub_zero', expect_congr_ae p (G := fun x => (A x : EReal)) ?_, expect_coe]
    filter_upwards [hP] with x hx; rw [hx, bsub_zero']
  · have h0 : ∫⁻ x, A x ∂p = 0 := by rw [lintegral_congr_ae hN]; simp
    rw [h0, zero_bsub', expect_congr_ae p (G := fun x => -(B x : EReal)) ?_, expect_neg_coe]
    filter_upwards [hN] with x hx; rw [hx, zero_bsub']
  · have hAc : ∫⁻ x, A x ∂p ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, c ∂p) (by simpa using hc)
        (lintegral_mono_ae (hD.mono fun x hx => hx.1))
    have hBc : ∫⁻ x, B x ∂p ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ _, c ∂p) (by simpa using hc)
        (lintegral_mono_ae (hD.mono fun x hx => hx.2))
    have hF : (fun x => bsub (A x) (B x)) =ᵐ[p] fun x => (A x : EReal) - (B x : EReal) := by
      filter_upwards [hD] with x hx
      unfold bsub; rw [if_neg (ne_top_of_le_ne_top hc hx.1)]
    rw [expect_congr_ae p hF]
    unfold bsub DupacovaWets.Consistency.expect
    rw [if_neg hAc]
    have hpos : ∀ᵐ x ∂p, ((A x : EReal) - (B x : EReal)).toENNReal = A x - B x := by
      filter_upwards [hD] with x hx
      exact toENNReal_coe_sub _ _ (ne_top_of_le_ne_top hc hx.1) (ne_top_of_le_ne_top hc hx.2)
    have hneg : ∀ᵐ x ∂p, (-((A x : EReal) - (B x : EReal))).toENNReal = B x - A x := by
      filter_upwards [hD] with x hx
      have h1 : A x ≠ ⊤ := ne_top_of_le_ne_top hc hx.1
      have h2 : B x ≠ ⊤ := ne_top_of_le_ne_top hc hx.2
      rw [← toENNReal_coe_sub _ _ h2 h1]
      congr 1
      lift A x to NNReal using h1 with a
      lift B x to NNReal using h2 with b
      have e : ∀ t : NNReal, ((t : ENNReal) : EReal) = ((t : ℝ) : EReal) := fun t => rfl
      rw [e, e, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg]
      congr 1; ring
    rw [lintegral_congr_ae hpos, lintegral_congr_ae hneg]
    have hle1 : ∫⁻ x, A x - B x ∂p ≤ ∫⁻ x, A x ∂p := lintegral_mono fun x => tsub_le_self
    have hle2 : ∫⁻ x, B x - A x ∂p ≤ ∫⁻ x, B x ∂p := lintegral_mono fun x => tsub_le_self
    rw [if_neg (ne_top_of_le_ne_top hAc hle1)]
    symm
    apply ereal_sub_eq_of_add_eq (ne_top_of_le_ne_top hAc hle1) hAc
      (ne_top_of_le_ne_top hBc hle2) hBc
    rw [← lintegral_add_right' _ hB, ← lintegral_add_right' _ hA]
    refine lintegral_congr fun x => ?_
    rw [tsub_add_eq_max, tsub_add_eq_max, max_comm]

/-! ### The mixing identity -/

/-- positive part of the cost of a sequence -/
noncomputable def costPos (M : Model S C W) (y : ℕ → Measure (S × C)) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, (M.g z.1 z.2).toENNReal ∂(y k)

/-- negative part of the cost of a sequence -/
noncomputable def costNeg (M : Model S C W) (y : ℕ → Measure (S × C)) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂(y k)

lemma seqCost_eq (M : Model S C W) (y : ℕ → Measure (S × C)) :
    seqCost M y = bsub (costPos M y) (costNeg M y) := rfl

lemma ae_Γ_of (M : Model S C W) {q : Measure (S × C)} (hq : q M.Γᶜ = 0) : ∀ᵐ z ∂q, z ∈ M.Γ := by
  rw [ae_iff]; exact hq

lemma gneg_zero_of_P (M : Model S C W) (hP : M.CaseP) (q : Measure (S × C)) (hq : q M.Γᶜ = 0) :
    ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂q = 0 := by
  rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
  filter_upwards [ae_Γ_of M hq] with z hz
  exact EReal.toENNReal_of_nonpos (by simpa using hP z.1 z.2 hz)

lemma gpos_zero_of_N (M : Model S C W) (hN : M.CaseN) (q : Measure (S × C)) (hq : q M.Γᶜ = 0) :
    ∫⁻ z, (M.g z.1 z.2).toENNReal ∂q = 0 := by
  rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
  filter_upwards [ae_Γ_of M hq] with z hz
  exact EReal.toENNReal_of_nonpos (hN z.1 z.2 hz)

lemma gpos_le_of_D (M : Model S C W) {b : ℝ}
    (hb : ∀ x, ∀ u ∈ M.U x, -(b : EReal) ≤ M.g x u ∧ M.g x u ≤ (b : EReal))
    (q : Measure (S × C)) [IsProbabilityMeasure q] (hq : q M.Γᶜ = 0) :
    ∫⁻ z, (M.g z.1 z.2).toENNReal ∂q ≤ ENNReal.ofReal b ∧
      ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂q ≤ ENNReal.ofReal b := by
  constructor
  · calc ∫⁻ z, (M.g z.1 z.2).toENNReal ∂q ≤ ∫⁻ _, ENNReal.ofReal b ∂q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_Γ_of M hq] with z hz
          rw [← EReal.real_coe_toENNReal]
          exact EReal.toENNReal_le_toENNReal (hb z.1 z.2 hz).2
      _ = ENNReal.ofReal b := by simp
  · calc ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂q ≤ ∫⁻ _, ENNReal.ofReal b ∂q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_Γ_of M hq] with z hz
          rw [← EReal.real_coe_toENNReal]
          refine EReal.toENNReal_le_toENNReal ?_
          have := (hb z.1 z.2 hz).1
          rw [EReal.neg_le] at this; exact this
      _ = ENNReal.ofReal b := by simp

lemma tsum_geom_bound (M : Model S C W) (hα : M.α < 1) (a : ℕ → ENNReal) (c : ENNReal)
    (ha : ∀ k, a k ≤ c) :
    ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * a k ≤ c * (1 - ENNReal.ofReal M.α)⁻¹ := by
  calc ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * a k ≤ ∑' k : ℕ, ENNReal.ofReal M.α ^ k * c := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [ENNReal.ofReal_pow M.α_pos.le]
        exact mul_le_mul_right (ha k) _
    _ = c * (1 - ENNReal.ofReal M.α)⁻¹ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]

lemma geom_bound_ne_top (M : Model S C W) (hα : M.α < 1) (b : ℝ) :
    ENNReal.ofReal b * (1 - ENNReal.ofReal M.α)⁻¹ ≠ ⊤ := by
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [ENNReal.inv_ne_top]
  intro h
  rw [tsub_eq_zero_iff_le, ENNReal.one_le_ofReal] at h
  linarith

/-- one-term mixing -/
lemma lintegral_mix_term (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p]
    (K : S → Measure (S × C)) (hK : Measurable K) (hKp : ∀ x, IsProbabilityMeasure (K x))
    (hKΓ : ∀ᵐ x ∂p, K x M.Γᶜ = 0) (h : S × C → ENNReal)
    (hh : ∀ q : Measure (S × C), IsFiniteMeasure q → q M.Γᶜ = 0 → AEMeasurable h q) :
    ∫⁻ z, h z ∂(p.bind K) = ∫⁻ x, ∫⁻ z, h z ∂(K x) ∂p ∧
      AEMeasurable (fun x => ∫⁻ z, h z ∂(K x)) p := by
  haveI : IsProbabilityMeasure (p.bind K) := isProbabilityMeasure_bind p K hK.aemeasurable hKp
  exact lintegral_bind_ae p K hK h (hh _ inferInstance (mix_compl_Γ M p K hK hKp hKΓ))

lemma tsum_mix (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p]
    (K : S → ℕ → Measure (S × C)) (hK : ∀ k, Measurable fun x => K x k)
    (hKp : ∀ x k, IsProbabilityMeasure (K x k)) (hKΓ : ∀ k, ∀ᵐ x ∂p, K x k M.Γᶜ = 0)
    (h : S × C → ENNReal)
    (hh : ∀ q : Measure (S × C), IsFiniteMeasure q → q M.Γᶜ = 0 → AEMeasurable h q) :
    ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, h z ∂(p.bind fun x => K x k) =
      ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, h z ∂(K x k) ∂p ∧
    AEMeasurable (fun x => ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, h z ∂(K x k)) p := by
  have hterm := fun k => lintegral_mix_term M p (fun x => K x k) (hK k) (fun x => hKp x k)
    (hKΓ k) h hh
  have hmeas : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (M.α ^ k) * ∫⁻ z, h z ∂(K x k)) p :=
    fun k => (hterm k).2.const_mul _
  refine ⟨?_, AEMeasurable.ennreal_tsum hmeas⟩
  rw [lintegral_tsum hmeas]
  refine tsum_congr fun k => ?_
  rw [(hterm k).1, lintegral_const_mul'' _ (hterm k).2]

lemma aemeasurable_gpos' (M : Model S C W) :
    ∀ q : Measure (S × C), IsFiniteMeasure q → q M.Γᶜ = 0 →
      AEMeasurable (fun z : S × C => (M.g z.1 z.2).toENNReal) q :=
  fun q _ hq => aemeasurable_gpos M q hq

lemma aemeasurable_gneg' (M : Model S C W) :
    ∀ q : Measure (S × C), IsFiniteMeasure q → q M.Γᶜ = 0 →
      AEMeasurable (fun z : S × C => (-(M.g z.1 z.2)).toENNReal) q :=
  fun q _ hq => aemeasurable_gneg M q hq

/-- **Mixing identity.** The cost of a mixture of control sequences is the average cost. -/
theorem seqCost_mix (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD)
    (p : Measure S) [IsProbabilityMeasure p]
    (K : S → ℕ → Measure (S × C)) (hK : ∀ k, Measurable fun x => K x k)
    (hKp : ∀ x k, IsProbabilityMeasure (K x k)) (hKΓ : ∀ k, ∀ᵐ x ∂p, K x k M.Γᶜ = 0) :
    seqCost M (fun k => p.bind fun x => K x k) =
      DupacovaWets.Consistency.expect p (fun x => seqCost M (K x)) := by
  obtain ⟨hpos, hposm⟩ := tsum_mix M p K hK hKp hKΓ _ (aemeasurable_gpos' M)
  obtain ⟨hneg, hnegm⟩ := tsum_mix M p K hK hKp hKΓ _ (aemeasurable_gneg' M)
  rw [seqCost_eq, costPos, costNeg, hpos, hneg]
  have hall : ∀ᵐ x ∂p, ∀ k, K x k M.Γᶜ = 0 := ae_all_iff.2 hKΓ
  refine bsub_lintegral_eq_expect p _ _ hposm hnegm ?_
  rcases hcase with hP | hN | ⟨hα, b, hb⟩
  · left
    filter_upwards [hall] with x hx
    simp [gneg_zero_of_P M hP _ (hx _)]
  · right; left
    filter_upwards [hall] with x hx
    simp [gpos_zero_of_N M hN _ (hx _)]
  · right; right
    refine ⟨_, geom_bound_ne_top M hα b, ?_⟩
    filter_upwards [hall] with x hx
    exact ⟨tsum_geom_bound M hα _ _ fun k => (gpos_le_of_D M hb (K x k) (hx k)).1,
      tsum_geom_bound M hα _ _ fun k => (gpos_le_of_D M hb (K x k) (hx k)).2⟩

end BSDev

-- ===== E =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace BSDev

open BertsekasShreve.BorelInfinite

lemma dirac_bind' {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (f : α → Measure β) (a : α) : (Measure.dirac a).bind f = f a := by
  have hae : f =ᵐ[Measure.dirac a] fun _ => f a := by
    rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]
  rw [Measure.bind_congr_right hae, Measure.bind, Measure.map_const]
  simp [Measure.join_dirac]

lemma expect_mono_ae {X : Type*} [MeasurableSpace X] (p : Measure X) {F G : X → EReal}
    (h : ∀ᵐ x ∂p, F x ≤ G x) :
    DupacovaWets.Consistency.expect p F ≤ DupacovaWets.Consistency.expect p G := by
  unfold DupacovaWets.Consistency.expect
  have h1 : ∫⁻ x, (F x).toENNReal ∂p ≤ ∫⁻ x, (G x).toENNReal ∂p :=
    lintegral_mono_ae (h.mono fun x hx => EReal.toENNReal_le_toENNReal hx)
  have h2 : ∫⁻ x, (-G x).toENNReal ∂p ≤ ∫⁻ x, (-F x).toENNReal ∂p :=
    lintegral_mono_ae (h.mono fun x hx => EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 hx))
  by_cases hG : ∫⁻ x, (G x).toENNReal ∂p = ⊤
  · rw [if_pos hG]; exact le_top
  · rw [if_neg hG, if_neg (ne_top_of_le_ne_top hG h1)]
    exact EReal.sub_le_sub (by exact_mod_cast h1) (by exact_mod_cast h2)

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

/-- the transition kernel as a kernel -/
noncomputable def tK (M : Model S C W) : Kernel (S × C) S := ⟨M.t, measurable_t M⟩

instance tK_markov (M : Model S C W) : IsMarkovKernel (tK M) := ⟨fun z => t_isProb M z⟩

/-- graph kernel `x ↦ δ_x ⊗ κ x` -/
noncomputable def grK (κ : Kernel S C) [IsMarkovKernel κ] : Kernel S (S × C) :=
  ⟨fun x => (κ x).map (fun u => (x, u)), measurable_graphMap κ⟩

instance grK_markov (κ : Kernel S C) [IsMarkovKernel κ] : IsMarkovKernel (grK κ) :=
  ⟨fun x => by simp only [grK, Kernel.coe_mk]; exact Measure.isProbabilityMeasure_map (by fun_prop)⟩

lemma grK_apply (κ : Kernel S C) [IsMarkovKernel κ] (x : S) :
    grK κ x = (κ x).map (fun u => (x, u)) := rfl

/-- the Borel Markov laws generated by the disintegration kernels of a feasible sequence -/
noncomputable def Feas.MS {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) [Nonempty C] : ℕ → Kernel S (S × C)
  | 0 => grK (hy.κ 0)
  | k + 1 => grK (hy.κ (k + 1)) ∘ₖ (tK M ∘ₖ Feas.MS hy k)

instance Feas.MS_markov {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) [Nonempty C] (k : ℕ) : IsMarkovKernel (hy.MS k) := by
  induction k with
  | zero => simp only [Feas.MS]; infer_instance
  | succ k ih => simp only [Feas.MS]; infer_instance

lemma Feas.MS_succ_apply {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) [Nonempty C] (k : ℕ) (x : S) :
    hy.MS (k + 1) x = ((hy.MS k x).bind M.t).bind (grK (hy.κ (k + 1))) := by
  simp only [Feas.MS, Kernel.comp_apply]
  rfl

lemma Feas.bind_MS {M : Model S C W} {p : Measure S} [IsProbabilityMeasure p]
    {y : ℕ → Measure (S × C)} (hy : Feas M p y) [Nonempty C] (k : ℕ) :
    p.bind (hy.MS k) = y k := by
  induction k with
  | zero =>
    simp only [Feas.MS]
    rw [show (⇑(grK (hy.κ 0)) : S → Measure (S × C)) = fun x => (hy.κ 0 x).map (fun u => (x, u))
      from rfl, bind_graph_eq_compProd]
    exact hy.disintegrate 0
  | succ k ih =>
    show (grK (hy.κ (k + 1)) ∘ₖ (tK M ∘ₖ hy.MS k)) ∘ₘ p = y (k + 1)
    rw [← Measure.comp_assoc, ← Measure.comp_assoc]
    change (grK (hy.κ (k + 1))) ∘ₘ ((tK M) ∘ₘ (p.bind (hy.MS k))) = y (k + 1)
    rw [ih]
    change (grK (hy.κ (k + 1))) ∘ₘ (feasState M p y (k + 1)) = y (k + 1)
    haveI := feasState_isProb hy (k + 1)
    change (feasState M p y (k + 1)).bind (fun x => (hy.κ (k + 1) x).map (fun u => (x, u))) = _
    rw [bind_graph_eq_compProd]
    exact hy.disintegrate (k + 1)

lemma Feas.ae_q_eq_MS {M : Model S C W} {p : Measure S} [IsProbabilityMeasure p]
    {y : ℕ → Measure (S × C)} (hy : Feas M p y) [Nonempty C] (ν : ℕ → UKernel S C)
    (G : ℕ → Set S) (hadm : ∀ k x, (ν k).toFun x (M.U x) = 1) (hGm : ∀ k, MeasurableSet (G k))
    (hG0 : ∀ k, feasState M p y k (G k)ᶜ = 0) (hνκ : ∀ k, ∀ x ∈ G k, (ν k).toFun x = hy.κ k x) :
    ∀ k, ∀ᵐ x ∂p, (markovPolicy M ν hadm).q (Measure.dirac x) k = hy.MS k x := by
  intro k
  induction k with
  | zero =>
    have : ∀ᵐ x ∂p, x ∈ G 0 := by rw [ae_iff]; exact hG0 0
    filter_upwards [this] with x hx
    rw [markov_q_zero, dirac_bind']
    simp only [gr, hνκ 0 x hx]
    rfl
  | succ k ih =>
    have hnull : ∀ᵐ x ∂p, ((hy.MS k x).bind M.t) (G (k + 1))ᶜ = 0 := by
      have h0 : ((tK M ∘ₖ hy.MS k) ∘ₘ p) (G (k + 1))ᶜ = 0 := by
        rw [← Measure.comp_assoc]
        change ((p.bind (hy.MS k)).bind M.t) (G (k + 1))ᶜ = 0
        rw [hy.bind_MS k]
        exact hG0 (k + 1)
      rw [Measure.bind_apply (hGm (k + 1)).compl (Kernel.aemeasurable _)] at h0
      have := (lintegral_eq_zero_iff (Kernel.measurable_coe _ (hGm (k + 1)).compl)).1 h0
      filter_upwards [this] with x hx
      rw [Kernel.comp_apply] at hx
      exact hx
    filter_upwards [ih, hnull] with x hx hxn
    rw [markov_q_succ, hx, hy.MS_succ_apply,
      Measure.bind_congr_right (ae_eq_gr (ν (k + 1)) (hy.κ (k + 1)) (G (k + 1)) (hνκ (k + 1)) _ hxn)]
    rfl

/-- **Prop 9.5, easy half.** Every feasible sequence costs at least the average of `J*`. -/
theorem expect_Jstar_le_seqCost (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD)
    (p : Measure S) [IsProbabilityMeasure p] {y : ℕ → Measure (S × C)} (hy : Feas M p y) :
    DupacovaWets.Consistency.expect p M.Jstar ≤ seqCost M y := by
  haveI := hy.isProb 0
  haveI : Nonempty (S × C) := nonempty_of_isProbabilityMeasure (y 0)
  haveI : Nonempty C := ⟨(Classical.arbitrary (S × C)).2⟩
  obtain ⟨ν, G, hadm, hGm, hG0, hνκ⟩ := hy.exists_kernels
  set π := markovPolicy M ν hadm
  have hae := ae_all_iff.2 (hy.ae_q_eq_MS ν G hadm hGm hG0 hνκ)
  have hy' : y = fun k => p.bind fun x => hy.MS k x := by
    funext k; exact (hy.bind_MS k).symm
  rw [hy', seqCost_mix M hcase p (fun x k => hy.MS k x) (fun k => (hy.MS k).measurable)
    (fun x k => inferInstance) ?_]
  · refine expect_mono_ae p ?_
    filter_upwards [hae] with x hx
    have : (fun k => hy.MS k x) = π.q (Measure.dirac x) := by funext k; exact (hx k).symm
    rw [this, ← cost_eq_seqCost]
    exact iInf_le _ π
  · intro k
    filter_upwards [hae] with x hx
    rw [← hx k]
    exact q_compl_Γ M π _ k

theorem expect_Jstar_le_Jbarstar (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD)
    (p : Measure S) [IsProbabilityMeasure p] :
    DupacovaWets.Consistency.expect p M.Jstar ≤ M.Jbarstar p := by
  rw [Jbarstar_eq_iInf]
  exact le_iInf₂ fun y hy => expect_Jstar_le_seqCost M hcase p hy

end BSDev

-- ===== F0 =====

/-! Closure properties of (ENNReal-valued) lower semianalytic functions on Polish spaces. -/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory Set

namespace BSDev

variable {X : Type*} [TopologicalSpace X] [PolishSpace X]

lemma analyticSet_univ' : AnalyticSet (Set.univ : Set X) := isClosed_univ.analyticSet

lemma lsa_analyticSet_le {h : X → ENNReal} (hh : IsLowerSemianalytic h) {r : ENNReal}
    (hr : r ≠ ⊤) : AnalyticSet {x | h x ≤ r} := by
  have : {x | h x ≤ r} = ⋂ m : ℕ, {x | h x < r + ((m : ENNReal) + 1)⁻¹} := by
    ext x; simp only [mem_setOf_eq, mem_iInter]
    exact ennreal_le_iff_forall_lt_add_inv hr
  rw [this]
  exact AnalyticSet.iInter fun m => hh _

/-- a countable supremum of lower semianalytic functions is lower semianalytic -/
lemma lsa_iSup {h : ℕ → X → ENNReal} (hh : ∀ n, IsLowerSemianalytic (h n)) :
    IsLowerSemianalytic (fun x => ⨆ n, h n x) := by
  intro c
  have : {x | ⨆ n, h n x < c} =
      ⋃ r : {r : NNReal // ((r : ENNReal) < c) ∧ ∃ q : ℚ, (q : ℝ) = r}, ⋂ n, {x | h n x ≤ r.1} := by
    ext x; simp only [mem_setOf_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hx
      obtain ⟨q, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hx
      refine ⟨⟨(q : ℝ).toNNReal, hq2.2, ⟨q, by rw [Real.coe_toNNReal _ (by exact_mod_cast hq1)]⟩⟩,
        fun n => ?_⟩
      exact (le_iSup (fun n => h n x) n).trans (le_of_lt hq2.1)
    · rintro ⟨⟨r, hr, _⟩, hx⟩
      exact lt_of_le_of_lt (iSup_le hx) hr
  rw [this]
  haveI : Countable {r : NNReal // ((r : ENNReal) < c) ∧ ∃ q : ℚ, (q : ℝ) = r} := by
    refine Function.Injective.countable (f := fun r => r.2.2.choose) ?_
    intro a b hab
    have ha := a.2.2.choose_spec
    have hb := b.2.2.choose_spec
    apply Subtype.ext
    apply NNReal.eq
    rw [← ha, ← hb]; simp only at hab; rw [hab]
  rcases isEmpty_or_nonempty {r : NNReal // ((r : ENNReal) < c) ∧ ∃ q : ℚ, (q : ℝ) = r} with he | hne
  · simp only [iUnion_of_empty]; exact analyticSet_empty
  · exact AnalyticSet.iUnion fun r => AnalyticSet.iInter fun n =>
      lsa_analyticSet_le (hh n) ENNReal.coe_ne_top

lemma lsa_finsetSum [T2Space X] {ι : Type*} (s : Finset ι) {h : ι → X → ENNReal}
    (hh : ∀ i, IsLowerSemianalytic (h i)) :
    IsLowerSemianalytic (fun x => ∑ i ∈ s, h i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsLowerSemianalytic.const (X := X) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact IsLowerSemianalytic.add (hh a) ih

lemma lsa_tsum [T2Space X] {h : ℕ → X → ENNReal} (hh : ∀ n, IsLowerSemianalytic (h n)) :
    IsLowerSemianalytic (fun x => ∑' n, h n x) := by
  have : (fun x => ∑' n, h n x) = fun x => ⨆ N, ∑ n ∈ Finset.range N, h n x := by
    funext x; exact ENNReal.tsum_eq_iSup_nat
  rw [this]
  exact lsa_iSup fun N => lsa_finsetSum _ hh

lemma lsa_const_mul {h : X → ENNReal} (hh : IsLowerSemianalytic h) {a : ENNReal} (ha0 : a ≠ 0)
    (hat : a ≠ ⊤) : IsLowerSemianalytic (fun x => a * h x) := by
  intro c
  have : {x | a * h x < c} = {x | h x < c / a} := by
    ext x; simp only [mem_setOf_eq]
    rw [mul_comm, ENNReal.lt_div_iff_mul_lt (Or.inl ha0) (Or.inl hat)]
  rw [this]; exact hh _

end BSDev

-- ===== F =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set

namespace BSDev

open BertsekasShreve.BorelInfinite

lemma measurableSet_eq_of_prob {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] {Φa Φb : X → Measure β} (ha : Measurable Φa)
    (hb : Measurable Φb) (hpa : ∀ x, IsProbabilityMeasure (Φa x))
    (hpb : ∀ x, IsProbabilityMeasure (Φb x)) : MeasurableSet {x | Φa x = Φb x} := by
  obtain ⟨P, hPc, hPpi, hPgen, hPm⟩ := exists_countable_piSystem_generating β
  have : {x | Φa x = Φb x} = ⋂ s ∈ P, {x | Φa x s = Φb x s} := by
    ext x; simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro h s _; rw [h]
    · intro h
      exact ext_of_generate_finite P hPgen hPpi h (by simp)
  rw [this]
  exact MeasurableSet.biInter hPc fun s hs =>
    measurableSet_eq_fun ((Measure.measurable_coe (hPm s hs)).comp ha)
      ((Measure.measurable_coe (hPm s hs)).comp hb)

lemma aset_inter {X : Type*} [TopologicalSpace X] [T2Space X] {s t : Set X} (hs : AnalyticSet s)
    (ht : AnalyticSet t) : AnalyticSet (s ∩ t) := by
  have : s ∩ t = ⋂ b : Bool, cond b s t := by
    ext x; simp [and_comm]
  rw [this]
  exact AnalyticSet.iInter fun b => by cases b <;> assumption

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

/-- the Polish space of sequences of probability measures on `S × C` -/
abbrev Seq (S C : Type*) [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace C]
    [MeasurableSpace C] := ℕ → WeakP (S × C)

/-- the sequence of measures encoded by a point of `Seq` -/
noncomputable def enc (y : Seq S C) : ℕ → Measure (S × C) := fun k => (y k).toMeasure

lemma measurable_enc (k : ℕ) : Measurable (fun y : Seq S C => enc y k) :=
  WeakP.measurable_toMeasure.comp (measurable_pi_apply k)

instance enc_isProb (y : Seq S C) (k : ℕ) : IsProbabilityMeasure (enc y k) := by
  unfold enc; infer_instance

/-- the graph of feasible sequences from Dirac initial states -/
def Dset (M : Model S C W) : Set (S × Seq S C) := {z | Feas M (Measure.dirac z.1) (enc z.2)}

/-- `{ν | ν(Γ) = 1}` -/
def GammaOne (M : Model S C W) : Set (WeakP (S × C)) := {ν | ν.toMeasure M.Γ = 1}

lemma gammaOne_analytic (M : Model S C W) : AnalyticSet (GammaOne M) := by
  have hA : AnalyticSet (Prod.snd ⁻¹' M.Γ : Set (WeakP (S × C) × (S × C))) :=
    MeasureTheory.AnalyticSet.preimage_of_continuous M.graph_analytic continuous_snd
  haveI : IsMarkovKernel (⟨WeakP.toMeasure, WeakP.measurable_toMeasure⟩ :
      Kernel (WeakP (S × C)) (S × C)) := ⟨fun ν => by simp only [Kernel.coe_mk]; infer_instance⟩
  have hgt : ∀ c : ENNReal, AnalyticSet {ν : WeakP (S × C) | c < ν.toMeasure M.Γ} := fun c =>
    MeasureTheory.AnalyticSet.kernel_section_gt hA
      (⟨WeakP.toMeasure, WeakP.measurable_toMeasure⟩ : Kernel (WeakP (S × C)) (S × C)) c
  have : GammaOne M = ⋂ n : ℕ, {ν : WeakP (S × C) | 1 - ((n : ENNReal) + 1)⁻¹ < ν.toMeasure M.Γ} := by
    ext ν; simp only [GammaOne, mem_setOf_eq, mem_iInter]
    constructor
    · intro h n; rw [h]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (by simp)
    · intro h
      apply le_antisymm prob_le_one
      by_contra hlt
      push_neg at hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (tsub_pos_of_lt hlt).ne'
      have h1 : ((n : ENNReal) + 1)⁻¹ + ν.toMeasure M.Γ < 1 := by
        have : ((n : ENNReal) + 1)⁻¹ ≤ (n : ENNReal)⁻¹ :=
          ENNReal.inv_le_inv.2 le_self_add
        have := lt_of_le_of_lt this hn
        rw [lt_tsub_iff_left] at this
        rwa [add_comm] at this
      have hle : ((n : ENNReal) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 le_add_self
      have h2 := ENNReal.add_lt_add_right (by simp : ((n : ENNReal) + 1)⁻¹ ≠ ⊤) (h n)
      rw [tsub_add_cancel_of_le hle, add_comm] at h2
      exact absurd (lt_trans h2 h1) (lt_irrefl _)
  rw [this]
  exact AnalyticSet.iInter fun n => hgt _

lemma Dset_eq (M : Model S C W) : Dset M =
    {z : S × Seq S C | z.2 0 ∈ GammaOne M} ∩
      {z : S × Seq S C | (enc z.2 0).map Prod.fst = Measure.dirac z.1} ∩
      ⋂ k : ℕ, ({z : S × Seq S C | z.2 (k + 1) ∈ GammaOne M} ∩
        {z : S × Seq S C | (enc z.2 (k + 1)).map Prod.fst = M.fbar (enc z.2 k)}) := by
  ext z
  simp only [Dset, Feas, Model.Ubar, GammaOne, mem_inter_iff, mem_setOf_eq, mem_iInter]
  constructor
  · rintro ⟨⟨_, h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2⟩, fun k => ⟨(h3 k).2.1, (h3 k).2.2⟩⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨inferInstance, h1, h2⟩, fun k => ⟨inferInstance, (h3 k).1, (h3 k).2⟩⟩

lemma Dset_analytic (M : Model S C W) : AnalyticSet (Dset M) := by
  rw [Dset_eq]
  have hcont : ∀ k, Continuous (fun z : S × Seq S C => z.2 k) := fun k =>
    (continuous_apply k).comp continuous_snd
  have hmeas : ∀ k, Measurable (fun z : S × Seq S C => enc z.2 k) := fun k =>
    (measurable_enc k).comp measurable_snd
  have hG : ∀ k, AnalyticSet {z : S × Seq S C | z.2 k ∈ GammaOne M} := fun k =>
    MeasureTheory.AnalyticSet.preimage_of_continuous (gammaOne_analytic M) (hcont k)
  have hfbar : Measurable (fun μ : Measure (S × C) => M.fbar μ) :=
    Measure.measurable_bind' (measurable_t M)
  refine aset_inter (aset_inter (hG 0) ?_) (AnalyticSet.iInter fun k =>
    aset_inter (hG (k + 1)) ?_)
  · refine MeasurableSet.analyticSet (measurableSet_eq_of_prob
      ((Measure.measurable_map _ measurable_fst).comp (hmeas 0))
      (Measure.measurable_dirac.comp measurable_fst) (fun z => ?_) (fun z => inferInstance))
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  · refine MeasurableSet.analyticSet (measurableSet_eq_of_prob
      ((Measure.measurable_map _ measurable_fst).comp (hmeas (k + 1)))
      (hfbar.comp (hmeas k)) (fun z => ?_) (fun z => fbar_isProb M _))
    exact Measure.isProbabilityMeasure_map (by fun_prop)

end BSDev

-- ===== F2 =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set

namespace BSDev

open BertsekasShreve.BorelInfinite

lemma toENNReal_lt_iff (x : EReal) {c : ENNReal} (hc : c ≠ ⊤) (hc0 : 0 < c) :
    x.toENNReal < c ↔ x < ((c.toReal : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot => simp [hc0, EReal.bot_lt_coe]
  | top => simp
  | coe r =>
    rw [EReal.real_coe_toENNReal, EReal.coe_lt_coe_iff]
    rcases le_or_gt 0 r with hr | hr
    · exact ENNReal.ofReal_lt_iff_lt_toReal hr hc
    · constructor
      · intro _; exact lt_of_lt_of_le hr ENNReal.toReal_nonneg
      · intro _; rw [ENNReal.ofReal_of_nonpos hr.le]; exact hc0

/-- `min((-x)⁺, n) + min((x+n)⁺, n) = n` -/
lemma min_neg_add_min (x : EReal) (n : ℕ) :
    min ((-x).toENNReal) (n : ENNReal) + min ((x + (n : ℝ)).toENNReal) (n : ENNReal) = n := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]; simp
  | coe r =>
    have e1 : (-(r : EReal)).toENNReal = ENNReal.ofReal (-r) := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    have e2 : ((r : EReal) + ((n : ℝ) : EReal)).toENNReal = ENNReal.ofReal (r + n) := by
      rw [← EReal.coe_add, EReal.real_coe_toENNReal]
    have en : (n : ENNReal) = ENNReal.ofReal n := by simp
    rw [e1, e2, en]
    rcases le_total r (-n) with h1 | h1
    · rw [min_eq_right (ENNReal.ofReal_le_ofReal (by linarith)),
        ENNReal.ofReal_of_nonpos (by linarith : r + n ≤ 0), min_eq_left zero_le, add_zero]
    rcases le_total r 0 with h2 | h2
    · rw [min_eq_left (ENNReal.ofReal_le_ofReal (by linarith)),
        min_eq_left (ENNReal.ofReal_le_ofReal (by linarith)),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0), min_eq_left zero_le, zero_add,
        min_eq_right (ENNReal.ofReal_le_ofReal (by linarith))]

/-- sublevel sets of `min((x+n)⁺, n)` -/
lemma min_add_lt_iff (x : EReal) (n : ℕ) {c : ENNReal} (hc0 : 0 < c) (hcn : c ≤ n) :
    min ((x + (n : ℝ)).toENNReal) (n : ENNReal) < c ↔ x < ((c.toReal - n : ℝ) : EReal) := by
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top (by simp) hcn
  rw [min_lt_iff, or_iff_left (not_lt.2 hcn), toENNReal_lt_iff _ hc hc0]
  induction x using EReal.rec with
  | bot =>
    simp only [EReal.bot_add]
    exact iff_of_true (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)
  | top => rw [EReal.top_add_coe]; simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

open Classical in
/-- `g⁺` on `Γ`, `⊤` off `Γ` -/
noncomputable def Ghat (M : Model S C W) : S × C → ENNReal :=
  fun z => if z ∈ M.Γ then (M.g z.1 z.2).toENNReal else ⊤

open Classical in
/-- `min((g+n)⁺, n)` on `Γ`, `n` off `Γ` -/
noncomputable def Hn (M : Model S C W) (n : ℕ) : S × C → ENNReal :=
  fun z => if z ∈ M.Γ then min ((M.g z.1 z.2 + (n : ℝ)).toENNReal) (n : ENNReal) else n

lemma Γ_top_analytic (M : Model S C W) :
    AnalyticSet {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ⊤} := by
  have : {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ⊤} =
      ⋃ n : ℕ, {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ((n : ℝ) : EReal)} := by
    ext z; simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨hz, hlt⟩
      induction h : M.g z.1 z.2 using EReal.rec with
      | bot => exact ⟨0, hz, EReal.bot_lt_coe _⟩
      | top => rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt r
        exact ⟨n, hz, by exact_mod_cast hn⟩
    · rintro ⟨n, hz, hlt⟩; exact ⟨hz, hlt.trans (EReal.coe_lt_top _)⟩
  rw [this]
  exact AnalyticSet.iUnion fun n => Γ_lt_analytic M n

lemma Ghat_lsa (M : Model S C W) : IsLowerSemianalytic (Ghat M) := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using analyticSet_empty
  rcases eq_or_ne c ⊤ with rfl | hct
  · have : {z | Ghat M z < ⊤} = {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ⊤} := by
      ext z; by_cases hz : z ∈ M.Γ <;> simp [Ghat, hz, EReal.toENNReal_ne_top_iff, lt_top_iff_ne_top]
    rw [this]; exact Γ_top_analytic M
  · have : {z | Ghat M z < c} = {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ((c.toReal : ℝ) : EReal)} := by
      ext z; by_cases hz : z ∈ M.Γ
      · simp [Ghat, hz, toENNReal_lt_iff _ hct (pos_iff_ne_zero.2 hc0)]
      · simp [Ghat, hz, lt_top_iff_ne_top, hct]
    rw [this]; exact Γ_lt_analytic M _

lemma Hn_le (M : Model S C W) (n : ℕ) (z : S × C) : Hn M n z ≤ n := by
  unfold Hn; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

lemma Hn_lsa (M : Model S C W) (n : ℕ) : IsLowerSemianalytic (Hn M n) := by
  intro c
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using analyticSet_empty
  rcases lt_or_ge (n : ENNReal) c with hnc | hcn
  · have : {z | Hn M n z < c} = univ := by
      ext z; simp only [mem_setOf_eq, mem_univ, iff_true]
      exact lt_of_le_of_lt (Hn_le M n z) hnc
    rw [this]; exact analyticSet_univ'
  · have : {z | Hn M n z < c} =
        {z : S × C | z ∈ M.Γ ∧ M.g z.1 z.2 < ((c.toReal - n : ℝ) : EReal)} := by
      ext z; by_cases hz : z ∈ M.Γ
      · simp only [Hn, hz, if_true, mem_setOf_eq, true_and]
        exact min_add_lt_iff _ n (pos_iff_ne_zero.2 hc0) hcn
      · simp only [Hn, hz, if_false, mem_setOf_eq, false_and, iff_false, not_lt]
        exact hcn
    rw [this]; exact Γ_lt_analytic M _

lemma Hn_aemeasurable (M : Model S C W) (n : ℕ) (q : Measure (S × C)) [IsFiniteMeasure q] :
    AEMeasurable (Hn M n) q :=
  aemeasurable_of_analytic_sublevels (Hn_lsa M n) q

lemma lintegral_gpos_eq_Ghat (M : Model S C W) (q : Measure (S × C)) (hq : q M.Γᶜ = 0) :
    ∫⁻ z, (M.g z.1 z.2).toENNReal ∂q = ∫⁻ z, Ghat M z ∂q := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_Γ_of M hq] with z hz
  simp [Ghat, hz]

lemma lintegral_min_gneg (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q]
    (hq : q M.Γᶜ = 0) (n : ℕ) :
    ∫⁻ z, min ((-(M.g z.1 z.2)).toENNReal) (n : ENNReal) ∂q = n - ∫⁻ z, Hn M n z ∂q := by
  have h1 : ∀ᵐ z ∂q, min ((-(M.g z.1 z.2)).toENNReal) (n : ENNReal) = n - Hn M n z := by
    filter_upwards [ae_Γ_of M hq] with z hz
    simp only [Hn, hz, if_true]
    exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top (by simp) (min_le_right _ _))
      (min_neg_add_min _ n)
  rw [lintegral_congr_ae h1, lintegral_sub' (Hn_aemeasurable M n q)
    (ne_top_of_le_ne_top (b := ∫⁻ _, (n : ENNReal) ∂q) (by simp)
      (lintegral_mono fun z => Hn_le M n z)) (Filter.Eventually.of_forall fun z => Hn_le M n z)]
  simp

lemma lintegral_gneg_eq_iSup (M : Model S C W) (q : Measure (S × C)) [IsProbabilityMeasure q]
    (hq : q M.Γᶜ = 0) :
    ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂q = ⨆ n : ℕ, ((n : ENNReal) - ∫⁻ z, Hn M n z ∂q) := by
  have hpt : ∀ z : S × C, (-(M.g z.1 z.2)).toENNReal =
      ⨆ n : ℕ, min ((-(M.g z.1 z.2)).toENNReal) (n : ENNReal) := by
    intro z
    rw [← inf_iSup_eq]; simp [ENNReal.iSup_natCast]
  simp_rw [← lintegral_min_gneg M q hq]
  rw [lintegral_congr (fun z => hpt z)]
  refine lintegral_iSup' (fun n => (aemeasurable_gneg M q hq).min aemeasurable_const) ?_
  exact Filter.Eventually.of_forall fun z i j hij => min_le_min le_rfl (by exact_mod_cast hij)

/-- the coefficients `α^k` -/
noncomputable def coef (M : Model S C W) (k : ℕ) : ENNReal := ENNReal.ofReal (M.α ^ k)

lemma coef_ne_zero (M : Model S C W) (k : ℕ) : coef M k ≠ 0 := by
  unfold coef; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact pow_pos M.α_pos k

lemma coef_ne_top (M : Model S C W) (k : ℕ) : coef M k ≠ ⊤ := ENNReal.ofReal_ne_top

/-- lower semianalytic representative of the positive cost -/
noncomputable def Phi (M : Model S C W) (y : Seq S C) : ENNReal :=
  ∑' k : ℕ, coef M k * ∫⁻ z, Ghat M z ∂(enc y k)

/-- the truncated negative cost -/
noncomputable def PsiTerm (M : Model S C W) (N n : ℕ) (y : Seq S C) : ENNReal :=
  (∑ k ∈ Finset.range N, coef M k * n) - ∑ k ∈ Finset.range N, coef M k * ∫⁻ z, Hn M n z ∂(enc y k)

/-- upper semianalytic representative of the negative cost -/
noncomputable def Psi (M : Model S C W) (y : Seq S C) : ENNReal :=
  ⨆ N : ℕ, ⨆ n : ℕ, PsiTerm M N n y

lemma lsa_lintegral_enc (M : Model S C W) {h : S × C → ENNReal} (hh : IsLowerSemianalytic h)
    (k : ℕ) : IsLowerSemianalytic (fun y : Seq S C => ∫⁻ z, h z ∂(enc y k)) := by
  have h1 : IsLowerSemianalytic (fun ν : WeakP (S × C) => ∫⁻ z, h z ∂ν.toMeasure) := by
    have := lintegral_lowerSemianalytic (X := WeakP (S × C)) (Y := S × C)
      (f := fun p => h p.2) (IsLowerSemianalytic.comp_continuous hh continuous_snd)
      (κ := WeakP.toMeasure) WeakP.measurable_toMeasure (fun ν => inferInstance)
    simpa using this
  exact IsLowerSemianalytic.comp_continuous h1 (continuous_apply k)

lemma Phi_lsa (M : Model S C W) : IsLowerSemianalytic (Phi M) :=
  lsa_tsum fun k => lsa_const_mul (lsa_lintegral_enc M (Ghat_lsa M) k) (coef_ne_zero M k)
    (coef_ne_top M k)

lemma PsiTerm_usa (M : Model S C W) (N n : ℕ) (d : ENNReal) :
    AnalyticSet {y | d < PsiTerm M N n y} := by
  set A := ∑ k ∈ Finset.range N, coef M k * n
  set B := fun y : Seq S C => ∑ k ∈ Finset.range N, coef M k * ∫⁻ z, Hn M n z ∂(enc y k)
  have hA : A ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (coef_ne_top M k) (by simp)
  have hBlsa : IsLowerSemianalytic B :=
    lsa_finsetSum _ fun k => lsa_const_mul (lsa_lintegral_enc M (Hn_lsa M n) k) (coef_ne_zero M k)
      (coef_ne_top M k)
  have hBA : ∀ y, B y ≤ A := fun y => Finset.sum_le_sum fun k _ => by
    gcongr
    calc ∫⁻ z, Hn M n z ∂(enc y k) ≤ ∫⁻ _, (n : ENNReal) ∂(enc y k) :=
          lintegral_mono fun z => Hn_le M n z
      _ = n := by simp
  have : {y | d < PsiTerm M N n y} = {y | B y < A - d} := by
    ext y; simp only [PsiTerm, mem_setOf_eq]
    rw [lt_tsub_iff_right, lt_tsub_iff_left]
  rw [this]; exact hBlsa _

lemma Psi_usa (M : Model S C W) (d : ENNReal) : AnalyticSet {y | d < Psi M y} := by
  have : {y | d < Psi M y} = ⋃ N : ℕ, ⋃ n : ℕ, {y | d < PsiTerm M N n y} := by
    ext y; simp [Psi, lt_iSup_iff]
  rw [this]
  exact AnalyticSet.iUnion fun N => AnalyticSet.iUnion fun n => PsiTerm_usa M N n d

lemma costPos_eq_Phi (M : Model S C W) (y : Seq S C) (hy : ∀ k, enc y k M.Γᶜ = 0) :
    costPos M (enc y) = Phi M y := by
  unfold costPos Phi
  refine tsum_congr fun k => ?_
  rw [lintegral_gpos_eq_Ghat M _ (hy k)]; rfl

lemma costNeg_eq_Psi (M : Model S C W) (y : Seq S C) (hy : ∀ k, enc y k M.Γᶜ = 0) :
    costNeg M (enc y) = Psi M y := by
  unfold costNeg Psi PsiTerm
  set I := fun (n k : ℕ) => ∫⁻ z, Hn M n z ∂(enc y k)
  have hI : ∀ n k, I n k ≤ n := fun n k => by
    calc I n k ≤ ∫⁻ _, (n : ENNReal) ∂(enc y k) := lintegral_mono fun z => Hn_le M n z
      _ = n := by simp
  have hmono : ∀ k, Monotone fun n : ℕ => coef M k * ((n : ENNReal) - I n k) := by
    intro k i j hij
    refine mul_le_mul_right ?_ _
    simp only [I]
    rw [← lintegral_min_gneg M _ (hy k), ← lintegral_min_gneg M _ (hy k)]
    exact lintegral_mono fun z => min_le_min le_rfl (by exact_mod_cast hij)
  calc ∑' k : ℕ, ENNReal.ofReal (M.α ^ k) * ∫⁻ z, (-(M.g z.1 z.2)).toENNReal ∂(enc y k)
      = ∑' k : ℕ, ⨆ n : ℕ, coef M k * ((n : ENNReal) - I n k) := by
        refine tsum_congr fun k => ?_
        rw [lintegral_gneg_eq_iSup M _ (hy k), ENNReal.mul_iSup]; rfl
    _ = ⨆ N : ℕ, ∑ k ∈ Finset.range N, ⨆ n : ℕ, coef M k * ((n : ENNReal) - I n k) :=
        ENNReal.tsum_eq_iSup_nat
    _ = ⨆ N : ℕ, ⨆ n : ℕ, ∑ k ∈ Finset.range N, coef M k * ((n : ENNReal) - I n k) := by
        congr 1; funext N
        exact ENNReal.finsetSum_iSup_of_monotone hmono
    _ = _ := by
        congr 1; funext N; congr 1; funext n
        have hle : ∀ k, coef M k * I n k ≤ coef M k * n := fun k => mul_le_mul_right (hI n k) _
        have hfin : ∑ k ∈ Finset.range N, coef M k * I n k ≠ ⊤ := ENNReal.sum_ne_top.2
          fun k _ => ENNReal.mul_ne_top (coef_ne_top M k) (ne_top_of_le_ne_top (by simp) (hI n k))
        refine ENNReal.eq_sub_of_add_eq hfin ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.mul_sub fun _ _ => coef_ne_top M k, tsub_add_cancel_of_le (hle k)]

lemma coe_lt_real_iff (a : ENNReal) (c : ℝ) : (a : EReal) < (c : EReal) ↔ a < ENNReal.ofReal c := by
  rcases le_or_gt c 0 with hc | hc
  · rw [ENNReal.ofReal_of_nonpos hc]
    simp only [not_lt_zero, iff_false, not_lt]
    exact le_trans (by exact_mod_cast hc) (EReal.coe_ennreal_nonneg a)
  · rcases eq_or_ne a ⊤ with rfl | ha
    · simp
    · lift a to NNReal using ha
      rw [show ((a : ENNReal) : EReal) = ((a : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff,
        ENNReal.coe_lt_ofReal]

lemma real_lt_coe_iff (b : ENNReal) {r : ℝ} (hr : 0 ≤ r) : (r : EReal) < (b : EReal) ↔ ENNReal.ofReal r < b := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  · lift b to NNReal using hb
    rw [show ((b : ENNReal) : EReal) = ((b : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff,
      ENNReal.ofReal_lt_iff_lt_toReal hr ENNReal.coe_ne_top]
    simp

lemma neg_coe_lt_iff (b : ENNReal) (c : ℝ) :
    -(b : EReal) < (c : EReal) ↔ (0 < c ∨ ENNReal.ofReal (-c) < b) := by
  rcases lt_or_ge 0 c with hc | hc
  · simp only [hc, true_or, iff_true]
    calc -(b : EReal) ≤ 0 := by rw [EReal.neg_le]; simpa using EReal.coe_ennreal_nonneg b
      _ < c := by exact_mod_cast hc
  · simp only [not_lt.2 hc, false_or]
    rw [EReal.neg_lt_comm, ← EReal.coe_neg, real_lt_coe_iff b (by linarith)]

lemma sub_lt_iff_rat (a b : ENNReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (c : ℝ) :
    (a : EReal) - (b : EReal) < (c : EReal) ↔
      ∃ q : ℚ, a < ENNReal.ofReal q ∧ ((q : ℝ) - c < 0 ∨ ENNReal.ofReal ((q : ℝ) - c) < b) := by
  lift a to NNReal using ha; lift b to NNReal using hb
  rw [show ((a : ENNReal) : EReal) = ((a : ℝ) : EReal) from rfl,
    show ((b : ENNReal) : EReal) = ((b : ℝ) : EReal) from rfl, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  constructor
  · intro h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a : ℝ) < c + b by linarith)
    refine ⟨q, ENNReal.coe_lt_ofReal.2 hq1, ?_⟩
    rcases lt_or_ge ((q : ℝ) - c) 0 with h' | h'
    · exact Or.inl h'
    · right
      rw [ENNReal.ofReal_lt_iff_lt_toReal h' ENNReal.coe_ne_top]
      simp; linarith
  · rintro ⟨q, hq1, hq2⟩
    rw [ENNReal.coe_lt_ofReal] at hq1
    have hb0 : (0 : ℝ) ≤ b := b.2
    rcases le_or_gt ((q : ℝ) - c) 0 with h0 | h0
    · linarith
    · rcases hq2 with h' | h'
      · linarith
      · rw [ENNReal.ofReal_lt_iff_lt_toReal h0.le ENNReal.coe_ne_top] at h'
        simp at h'; linarith

/-- the cost on the feasible graph -/
noncomputable def Dcost (M : Model S C W) : Dset M → EReal := fun z => seqCost M (enc z.1.2)

lemma Dset_compl_Γ {M : Model S C W} {z : S × Seq S C} (hz : z ∈ Dset M) (k : ℕ) :
    enc z.2 k M.Γᶜ = 0 := Feas.compl_Γ hz k

lemma Dset_seqCost (M : Model S C W) {z : S × Seq S C} (hz : z ∈ Dset M) :
    seqCost M (enc z.2) = bsub (Phi M z.2) (Psi M z.2) := by
  rw [seqCost_eq, costPos_eq_Phi M _ (Dset_compl_Γ hz), costNeg_eq_Psi M _ (Dset_compl_Γ hz)]

theorem Dcost_lsa (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD) :
    BertsekasShreve.AnalyticSelection.IsLowerSemianalytic (Dset M) (Dcost M) := by
  refine ⟨Dset_analytic M, fun c => ?_⟩
  have hset : Subtype.val '' {z : Dset M | Dcost M z < c} =
      Dset M ∩ {z | bsub (Phi M z.2) (Psi M z.2) < (c : EReal)} := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, ?_⟩
      simp only [mem_setOf_eq]; rw [← Dset_seqCost M w.2]; exact hw
    · rintro ⟨hz, hlt⟩
      refine ⟨⟨z, hz⟩, ?_, rfl⟩
      simp only [mem_setOf_eq, Dcost]; rw [Dset_seqCost M hz]; exact hlt
  rw [hset]
  have hsnd : ∀ {T : Set (Seq S C)}, AnalyticSet T → AnalyticSet (Dset M ∩ {z | z.2 ∈ T}) :=
    fun hT => aset_inter (Dset_analytic M)
      (MeasureTheory.AnalyticSet.preimage_of_continuous hT continuous_snd)
  rcases hcase with hP | hN | ⟨hα, b, hb⟩
  · -- (P): the negative part vanishes
    have : Dset M ∩ {z | bsub (Phi M z.2) (Psi M z.2) < (c : EReal)} =
        Dset M ∩ {z | z.2 ∈ {y | Phi M y < ENNReal.ofReal c}} := by
      ext z; simp only [mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hz, h⟩
        have h0 : Psi M z.2 = 0 := by
          rw [← costNeg_eq_Psi M _ (Dset_compl_Γ hz)]
          unfold costNeg; simp [gneg_zero_of_P M hP _ (Dset_compl_Γ hz _)]
        rw [h0, bsub_zero', coe_lt_real_iff] at h; exact ⟨hz, h⟩
      · rintro ⟨hz, h⟩
        have h0 : Psi M z.2 = 0 := by
          rw [← costNeg_eq_Psi M _ (Dset_compl_Γ hz)]
          unfold costNeg; simp [gneg_zero_of_P M hP _ (Dset_compl_Γ hz _)]
        rw [h0, bsub_zero', coe_lt_real_iff]; exact ⟨hz, h⟩
    rw [this]; exact hsnd (Phi_lsa M _)
  · -- (N): the positive part vanishes
    have : Dset M ∩ {z | bsub (Phi M z.2) (Psi M z.2) < (c : EReal)} =
        Dset M ∩ {z | z.2 ∈ {y | 0 < c ∨ ENNReal.ofReal (-c) < Psi M y}} := by
      ext z; simp only [mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨hz, h⟩
        have h0 : Phi M z.2 = 0 := by
          rw [← costPos_eq_Phi M _ (Dset_compl_Γ hz)]
          unfold costPos; simp [gpos_zero_of_N M hN _ (Dset_compl_Γ hz _)]
        rw [h0, zero_bsub', neg_coe_lt_iff] at h; exact ⟨hz, h⟩
      · rintro ⟨hz, h⟩
        have h0 : Phi M z.2 = 0 := by
          rw [← costPos_eq_Phi M _ (Dset_compl_Γ hz)]
          unfold costPos; simp [gpos_zero_of_N M hN _ (Dset_compl_Γ hz _)]
        rw [h0, zero_bsub', neg_coe_lt_iff]; exact ⟨hz, h⟩
    rw [this]
    refine hsnd ?_
    by_cases hc : 0 < c
    · simp only [hc, true_or, setOf_true]; exact analyticSet_univ'
    · simp only [hc, false_or]; exact Psi_usa M _
  · -- (D): both parts are bounded
    set B0 := ENNReal.ofReal b * (1 - ENNReal.ofReal M.α)⁻¹
    have hB0 : B0 ≠ ⊤ := geom_bound_ne_top M hα b
    have hbd : ∀ z ∈ Dset M, Phi M z.2 ≤ B0 ∧ Psi M z.2 ≤ B0 := by
      intro z hz
      haveI := fun k => (inferInstance : IsProbabilityMeasure (enc z.2 k))
      rw [← costPos_eq_Phi M _ (Dset_compl_Γ hz), ← costNeg_eq_Psi M _ (Dset_compl_Γ hz)]
      exact ⟨tsum_geom_bound M hα _ _ fun k => (gpos_le_of_D M hb (enc z.2 k) (Dset_compl_Γ hz k)).1,
        tsum_geom_bound M hα _ _ fun k => (gpos_le_of_D M hb (enc z.2 k) (Dset_compl_Γ hz k)).2⟩
    have : Dset M ∩ {z | bsub (Phi M z.2) (Psi M z.2) < (c : EReal)} =
        Dset M ∩ {z | z.2 ∈ ⋃ q : ℚ, ({y | Phi M y < ENNReal.ofReal q} ∩
          {y | (q : ℝ) - c < 0 ∨ ENNReal.ofReal ((q : ℝ) - c) < Psi M y})} := by
      ext z; simp only [mem_inter_iff, mem_setOf_eq, mem_iUnion]
      constructor
      · rintro ⟨hz, h⟩
        have h1 := hbd z hz
        unfold bsub at h
        rw [if_neg (ne_top_of_le_ne_top hB0 h1.1), sub_lt_iff_rat _ _ (ne_top_of_le_ne_top hB0 h1.1)
          (ne_top_of_le_ne_top hB0 h1.2)] at h
        exact ⟨hz, h⟩
      · rintro ⟨hz, h⟩
        have h1 := hbd z hz
        refine ⟨hz, ?_⟩
        unfold bsub
        rw [if_neg (ne_top_of_le_ne_top hB0 h1.1), sub_lt_iff_rat _ _ (ne_top_of_le_ne_top hB0 h1.1)
          (ne_top_of_le_ne_top hB0 h1.2)]
        exact h
    rw [this]
    refine hsnd (AnalyticSet.iUnion fun q => aset_inter (Phi_lsa M _) ?_)
    by_cases hq : (q : ℝ) - c < 0
    · simp only [hq, true_or, setOf_true]; exact analyticSet_univ'
    · simp only [hq, false_or]; exact Psi_usa M _

end BSDev

-- ===== G =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set

namespace BSDev

open BertsekasShreve.BorelInfinite

/-- approximants used with the selection theorem -/
noncomputable def approxF {X : Type*} (J : X → EReal) (n : ℕ) (x : X) : EReal :=
  if J x = ⊥ then (((-((n : ℝ) + 1)) : ℝ) : EReal) else J x + (((1 / ((n : ℝ) + 1)) : ℝ) : EReal)

lemma approxF_pos_le {X : Type*} (J : X → EReal) (n : ℕ) (x : X) :
    (approxF J n x).toENNReal ≤ (J x).toENNReal + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
  unfold approxF
  split_ifs with h
  · rw [EReal.toENNReal_of_nonpos (by exact_mod_cast (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)] :
      (-((n : ℝ) + 1)) ≤ 0))]; exact zero_le
  · induction hJ : J x using EReal.rec with
    | bot => exact absurd hJ h
    | top => simp
    | coe r =>
      rw [← EReal.coe_add, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
      calc ENNReal.ofReal (r + 1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal (max r 0 + 1 / ((n : ℝ) + 1)) :=
            ENNReal.ofReal_le_ofReal (by linarith [le_max_left r 0])
        _ = ENNReal.ofReal (max r 0) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
            ENNReal.ofReal_add (le_max_right _ _) (by positivity)
        _ = _ := by rw [ENNReal.ofReal_max]; simp

lemma approxF_neg_mono {X : Type*} (J : X → EReal) (x : X) :
    Monotone fun n : ℕ => (-(approxF J n x)).toENNReal := by
  intro i j hij
  apply EReal.toENNReal_le_toENNReal
  rw [EReal.neg_le_neg_iff]
  unfold approxF
  split_ifs with h
  · have : ((i : ℝ)) ≤ j := by exact_mod_cast hij
    exact_mod_cast (by linarith : -((j : ℝ) + 1) ≤ -((i : ℝ) + 1))
  · have : ((i : ℝ)) ≤ j := by exact_mod_cast hij
    gcongr

lemma approxF_neg_iSup {X : Type*} (J : X → EReal) (x : X) :
    ⨆ n : ℕ, (-(approxF J n x)).toENNReal = (-(J x)).toENNReal := by
  unfold approxF
  induction hJ : J x using EReal.rec with
  | bot =>
    simp only [if_true, EReal.neg_bot, EReal.toENNReal_top]
    refine eq_top_iff.2 ?_
    have : ⨆ n : ℕ, (n : ENNReal) ≤ ⨆ n : ℕ, (-(((-((n : ℝ) + 1)) : ℝ) : EReal)).toENNReal := by
      refine iSup_mono fun n => ?_
      rw [← EReal.coe_neg, neg_neg, EReal.real_coe_toENNReal]
      rw [show (n : ENNReal) = ENNReal.ofReal n by simp]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rwa [ENNReal.iSup_natCast] at this
  | top => simp
  | coe r =>
    simp only [EReal.coe_ne_bot, if_false]
    have e : ∀ n : ℕ, (-((r : EReal) + (((1 / ((n : ℝ) + 1)) : ℝ) : EReal))).toENNReal =
        ENNReal.ofReal (-r - 1 / ((n : ℝ) + 1)) := by
      intro n; rw [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal]; ring_nf
    simp_rw [e]
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    refine iSup_eq_of_tendsto ?_ ?_
    · intro i j hij
      have : ((i : ℝ)) ≤ j := by exact_mod_cast hij
      exact ENNReal.ofReal_le_ofReal (by
        have := one_div_le_one_div_of_le (by positivity : (0:ℝ) < i + 1) (by linarith : (i:ℝ) + 1 ≤ j + 1)
        linarith)
    · refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have := h.const_sub (-r)
      simpa using this

lemma ereal_le_coe_sub_coe {v : ℝ} {c B : ENNReal} (hc : c ≠ ⊤) (h : (v : EReal) ≤ (c : EReal) - (B : EReal)) :
    B ≠ ⊤ ∧ B.toReal ≤ c.toReal - v := by
  have hB : B ≠ ⊤ := by
    rintro rfl
    have : (c : EReal) - ((⊤ : ENNReal) : EReal) = ⊥ := by
      rw [EReal.coe_ennreal_top]; exact EReal.sub_top _
    rw [this] at h; exact absurd h (not_le.2 (EReal.bot_lt_coe v))
  refine ⟨hB, ?_⟩
  lift c to NNReal using hc; lift B to NNReal using hB
  rw [show ((c : ENNReal) : EReal) = ((c : ℝ) : EReal) from rfl,
    show ((B : ENNReal) : EReal) = ((B : ℝ) : EReal) from rfl, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at h
  simp; linarith

lemma coe_sub_coe_lt_top {c B : ENNReal} (hc : c ≠ ⊤) : (c : EReal) - (B : EReal) < ⊤ := by
  rcases eq_or_ne B ⊤ with rfl | hB
  · rw [EReal.coe_ennreal_top, EReal.sub_top]; exact bot_lt_top
  · lift c to NNReal using hc; lift B to NNReal using hB
    rw [show ((c : ENNReal) : EReal) = ((c : ℝ) : EReal) from rfl,
      show ((B : ENNReal) : EReal) = ((B : ℝ) : EReal) from rfl, ← EReal.coe_sub]
    exact EReal.coe_lt_top _

lemma expect_le_of_approx {X : Type*} [MeasurableSpace X] (p : Measure X)
    [IsProbabilityMeasure p] (J : X → EReal)
    (hJ : AEMeasurable J p) (V : EReal)
    (hV : ∀ n : ℕ, V ≤ DupacovaWets.Consistency.expect p (approxF J n)) :
    V ≤ DupacovaWets.Consistency.expect p J := by
  unfold DupacovaWets.Consistency.expect at hV ⊢
  set a := ∫⁻ x, (J x).toENNReal ∂p
  by_cases ha : a = ⊤
  · rw [if_pos ha]; exact le_top
  rw [if_neg ha]
  set B : ℕ → ENNReal := fun n => ∫⁻ x, (-(approxF J n x)).toENNReal ∂p
  set b := ∫⁻ x, (-(J x)).toENNReal ∂p
  set δ : ℕ → ENNReal := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hA : ∀ n, ∫⁻ x, (approxF J n x).toENNReal ∂p ≤ a + δ n := by
    intro n
    calc ∫⁻ x, (approxF J n x).toENNReal ∂p
        ≤ ∫⁻ x, ((J x).toENNReal + δ n) ∂p :=
          lintegral_mono fun x => approxF_pos_le J n x
      _ = a + δ n := by rw [lintegral_add_right _ measurable_const]; simp [a]
  have hδ : ∀ n, δ n ≠ ⊤ := fun n => ENNReal.ofReal_ne_top
  have hV' : ∀ n, V ≤ ((a + δ n : ENNReal) : EReal) - (B n : EReal) := by
    intro n
    have h1 := hV n
    rw [if_neg (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ha, hδ n⟩) (hA n))] at h1
    exact h1.trans (EReal.sub_le_sub (by exact_mod_cast hA n) le_rfl)
  -- `B n ↑ b`
  have hmeas : ∀ n, AEMeasurable (fun x => (-(approxF J n x)).toENNReal) p := by
    intro n
    have hφ : Measurable (fun e : EReal => (-(if e = ⊥ then (((-((n : ℝ) + 1)) : ℝ) : EReal)
        else e + (((1 / ((n : ℝ) + 1)) : ℝ) : EReal))).toENNReal) := by
      refine EReal.continuous_toENNReal.measurable.comp (measurable_neg.comp ?_)
      refine Measurable.ite (measurableSet_singleton ⊥) measurable_const ?_
      exact measurable_id.add_const _
    exact hφ.comp_aemeasurable hJ
  have hb : b = ⨆ n, B n := by
    simp only [b, B]
    rw [← lintegral_iSup' hmeas (Filter.Eventually.of_forall fun x => approxF_neg_mono J x)]
    exact lintegral_congr fun x => (approxF_neg_iSup J x).symm
  induction V using EReal.rec with
  | bot => exact bot_le
  | top =>
    exact absurd (hV' 0) (not_le.2 (coe_sub_coe_lt_top (ENNReal.add_ne_top.2 ⟨ha, hδ 0⟩)))
  | coe v =>
    have hBn := fun n => ereal_le_coe_sub_coe (ENNReal.add_ne_top.2 ⟨ha, hδ n⟩) (hV' n)
    have hBmono : Monotone B := fun i j hij =>
      lintegral_mono fun x => approxF_neg_mono J x hij
    have hsum : ∀ n, (a + δ n).toReal = a.toReal + 1 / ((n : ℝ) + 1) := by
      intro n
      rw [ENNReal.toReal_add ha (hδ n), ENNReal.toReal_ofReal (by positivity)]
    have hBm : ∀ m, (B m).toReal ≤ a.toReal - v := by
      intro m
      have ht : Filter.Tendsto (fun n : ℕ => a.toReal + 1 / ((n : ℝ) + 1) - v) Filter.atTop
          (nhds (a.toReal - v)) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add a.toReal
        simpa using this.sub_const v
      refine ge_of_tendsto ht ?_
      rw [Filter.eventually_atTop]
      refine ⟨m, fun n hn => ?_⟩
      calc (B m).toReal ≤ (B n).toReal := ENNReal.toReal_mono (hBn n).1 (hBmono hn)
        _ ≤ (a + δ n).toReal - v := (hBn n).2
        _ = _ := by rw [hsum n]
    have hnonneg : 0 ≤ a.toReal - v := le_trans ENNReal.toReal_nonneg (hBm 0)
    have hble : b ≤ ENNReal.ofReal (a.toReal - v) := by
      rw [hb]
      refine iSup_le fun m => ?_
      rw [← ENNReal.ofReal_toReal (hBn m).1]
      exact ENNReal.ofReal_le_ofReal (hBm m)
    have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hble
    have hbr : b.toReal ≤ a.toReal - v := ENNReal.toReal_le_of_le_ofReal hnonneg hble
    rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hbt, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    linarith

variable {S C W : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [PolishSpace C] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace W]

/-- lift a feasible sequence to `Seq` -/
noncomputable def liftSeq {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) : Seq S C := fun k => (⟨y k, hy.isProb k⟩ : ProbabilityMeasure (S × C))

lemma enc_liftSeq {M : Model S C W} {p : Measure S} {y : ℕ → Measure (S × C)}
    (hy : Feas M p y) : enc (liftSeq hy) = y := rfl

/-- a feasible sequence from any probability measure -/
noncomputable def dfltSeq (M : Model S C W) (p : Measure S) : ℕ → Measure (S × C)
  | 0 => dflt M p
  | k + 1 => dflt M (M.fbar (dfltSeq M p k))

lemma dfltSeq_feas (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p] :
    Feas M p (dfltSeq M p) := by
  have h : ∀ k, dfltSeq M p k ∈ M.Ubar (feasState M p (dfltSeq M p) k) := by
    intro k
    induction k with
    | zero => exact dflt_mem M p
    | succ k ih =>
      haveI := Ubar_isProb ih
      haveI : IsProbabilityMeasure (feasState M p (dfltSeq M p) (k + 1)) :=
        fbar_isProb M (dfltSeq M p k)
      exact dflt_mem M _
  exact ⟨h 0, fun k => h (k + 1)⟩

lemma fst_Dset (M : Model S C W) : Prod.fst '' Dset M = univ := by
  ext x; simp only [mem_image, mem_univ, iff_true]
  exact ⟨(x, liftSeq (dfltSeq_feas M (Measure.dirac x))), dfltSeq_feas M _, rfl⟩

lemma partialInf_Dcost (M : Model S C W) (x : Prod.fst '' Dset M) :
    BertsekasShreve.AnalyticSelection.partialInf (Dset M) (Dcost M) x = M.Jstar x := by
  rw [Jstar_eq_Jbarstar_dirac, Jbarstar_eq_iInf]
  unfold BertsekasShreve.AnalyticSelection.partialInf Dcost
  apply le_antisymm
  · refine le_iInf₂ fun y hy => ?_
    exact iInf₂_le (liftSeq hy) (show ((x : S), liftSeq hy) ∈ Dset M from hy)
  · refine le_iInf₂ fun y hy => ?_
    exact iInf₂_le (enc y) hy

/-- **Corollary 9.4.1** (Polish version): `J*` is lower semianalytic. -/
theorem Jstar_lsa (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD) :
    IsLowerSemianalyticFun M.Jstar := by
  refine ⟨analyticSet_univ', fun c => ?_⟩
  have hf := (Dcost_lsa M hcase).2 c
  have : Subtype.val '' {x : (Set.univ : Set S) | M.Jstar x < (c : EReal)} =
      Prod.fst '' (Subtype.val '' {z : Dset M | Dcost M z < c}) := by
    ext x; constructor
    · rintro ⟨x', hx', rfl⟩
      have hx : (x' : S) ∈ Prod.fst '' Dset M := by rw [fst_Dset]; trivial
      have := partialInf_Dcost M ⟨x', hx⟩
      simp only [mem_setOf_eq] at hx'
      rw [← this] at hx'
      unfold BertsekasShreve.AnalyticSelection.partialInf at hx'
      simp only [iInf_lt_iff] at hx'
      obtain ⟨y, hy, hlt⟩ := hx'
      exact ⟨(x', y), ⟨⟨(x', y), hy⟩, hlt, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨⟨w.1.1, trivial⟩, ?_, rfl⟩
      simp only [mem_setOf_eq]
      have hx : w.1.1 ∈ Prod.fst '' Dset M := ⟨w.1, w.2, rfl⟩
      rw [← partialInf_Dcost M ⟨w.1.1, hx⟩]
      unfold BertsekasShreve.AnalyticSelection.partialInf
      refine lt_of_le_of_lt (iInf₂_le w.1.2 w.2) ?_
      exact hw
  rw [this]
  exact hf.image_of_continuous continuous_fst

/-- an ε-optimal universally measurable selector of feasible sequences -/
lemma exists_eps_selector (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD) (ε : ℝ)
    (hε : 0 < ε) :
    ∃ φ : S → Seq S C, (∀ x, (x, φ x) ∈ Dset M) ∧
      (∀ B : Set (Seq S C), MeasurableSet B →
        BertsekasShreve.AnalyticSelection.IsUniversallyMeasurable (φ ⁻¹' B)) ∧
      ∀ x, (M.Jstar x ≠ ⊥ → seqCost M (enc (φ x)) ≤ M.Jstar x + (ε : EReal)) ∧
        (M.Jstar x = ⊥ → seqCost M (enc (φ x)) ≤ ((-1 / ε : ℝ) : EReal)) := by
  haveI := polish_isBorelSpace S
  haveI := polish_isBorelSpace (Seq S C)
  obtain ⟨hA, -⟩ := BertsekasShreve.AnalyticSelection.lower_semianalytic_selection (Dset M)
    (Dset_analytic M) (Dcost M) (Dcost_lsa M hcase)
  obtain ⟨φ, hφ, hφm, hbd⟩ := hA ε hε
  have hmem : ∀ x : S, x ∈ Prod.fst '' Dset M := fun x => by rw [fst_Dset]; trivial
  refine ⟨fun x => φ ⟨x, hmem x⟩, fun x => hφ ⟨x, hmem x⟩, fun B hB => ?_, fun x => ?_⟩
  · have h1 := hφm.2 B hB
    have h2 : Subtype.val '' (φ ⁻¹' B) = (fun x => φ ⟨x, hmem x⟩) ⁻¹' B := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨⟨x, hmem x⟩, hx, rfl⟩
    rw [← h2]
    exact um_of_analyticallyMeasurable
      (fun A hA => BertsekasShreve.AnalyticSelection.analytic_universallyMeasurable A hA) _ h1
  · have := hbd ⟨x, hmem x⟩
    rw [partialInf_Dcost] at this
    exact this

/-- mixtures of feasible sequences from Dirac states are feasible -/
lemma mix_feas (M : Model S C W) (p : Measure S) [IsProbabilityMeasure p]
    (K : S → ℕ → Measure (S × C)) (hK : ∀ k, Measurable fun x => K x k)
    (hKp : ∀ x k, IsProbabilityMeasure (K x k))
    (hKf : ∀ᵐ x ∂p, Feas M (Measure.dirac x) (K x)) :
    Feas M p (fun k => p.bind fun x => K x k) := by
  have hprob : ∀ k, IsProbabilityMeasure (p.bind fun x => K x k) := fun k =>
    isProbabilityMeasure_bind p _ (hK k).aemeasurable fun x => hKp x k
  have hΓ : ∀ k, (p.bind fun x => K x k) M.Γ = 1 := by
    intro k
    haveI := hprob k
    refine measure_Γ_eq_one M _ (mix_compl_Γ M p _ (hK k) (fun x => hKp x k) ?_)
    filter_upwards [hKf] with x hx
    exact hx.compl_Γ k
  refine ⟨⟨hprob 0, hΓ 0, ?_⟩, fun k => ⟨hprob (k + 1), hΓ (k + 1), ?_⟩⟩
  · rw [map_bind_eq _ _ (hK 0).aemeasurable _ measurable_fst]
    rw [Measure.bind_congr_right (g := Measure.dirac) ?_]
    · exact Measure.bind_dirac
    · filter_upwards [hKf] with x hx
      exact hx.1.2.2
  · rw [map_bind_eq _ _ (hK (k + 1)).aemeasurable _ measurable_fst]
    rw [Measure.bind_congr_right (g := fun x => (K x k).bind M.t) ?_]
    · simp only [Model.fbar]
      rw [Measure.bind_bind (hK k).aemeasurable (measurable_t M).aemeasurable]
    · filter_upwards [hKf] with x hx
      exact (hx.2 k).2.2

lemma lsaFun_aemeasurable {J : S → EReal} (hJ : IsLowerSemianalyticFun J) (p : Measure S)
    [IsFiniteMeasure p] : AEMeasurable J p := by
  have hr : ∀ r : ℝ, NullMeasurableSet {x | J x < (r : EReal)} p := by
    intro r
    have : {x | J x < (r : EReal)} = Subtype.val '' {x : (Set.univ : Set S) | J x < (r : EReal)} := by
      ext x; simp
    rw [this]
    exact MeasureTheory.AnalyticSet.nullMeasurableSet (hJ.2 r) p
  refine NullMeasurable.aemeasurable ?_
  refine measurable_of_Iio (δ := NullMeasurableSpace S p) fun c => ?_
  change NullMeasurableSet (J ⁻¹' Set.Iio c) p
  induction c using EReal.rec with
  | bot => simp
  | coe r => exact hr r
  | top =>
    have : J ⁻¹' Set.Iio ⊤ = ⋃ n : ℕ, {x | J x < ((n : ℝ) : EReal)} := by
      ext x; simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq]
      constructor
      · intro hx
        induction h : J x using EReal.rec with
        | bot => exact ⟨0, EReal.bot_lt_coe _⟩
        | top => rw [h] at hx; exact absurd hx (lt_irrefl _)
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          exact ⟨n, by exact_mod_cast hn⟩
      · rintro ⟨n, hn⟩; exact hn.trans (EReal.coe_lt_top _)
    rw [this]
    exact NullMeasurableSet.iUnion fun n => hr n

/-- **Prop 9.5, hard half** (Polish version). -/
theorem Jbarstar_le_expect_Jstar (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD)
    (p : Measure S) [IsProbabilityMeasure p] :
    M.Jbarstar p ≤ DupacovaWets.Consistency.expect p M.Jstar := by
  refine expect_le_of_approx p M.Jstar (lsaFun_aemeasurable (Jstar_lsa M hcase) p) _ fun n => ?_
  set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  obtain ⟨φ, hφD, hφm, hφb⟩ := exists_eps_selector M hcase ε hεpos
  have hφa : AEMeasurable φ p :=
    NullMeasurable.aemeasurable fun B hB => nullMeasurableSet_of_um (hφm B hB) p
  set φ' := hφa.mk φ
  have hφ'm : Measurable φ' := hφa.measurable_mk
  have hφae : φ =ᵐ[p] φ' := hφa.ae_eq_mk
  set K : S → ℕ → Measure (S × C) := fun x k => enc (φ' x) k
  have hK : ∀ k, Measurable fun x => K x k := fun k => (measurable_enc k).comp hφ'm
  have hKp : ∀ x k, IsProbabilityMeasure (K x k) := fun x k => inferInstance
  have hKf : ∀ᵐ x ∂p, Feas M (Measure.dirac x) (K x) := by
    filter_upwards [hφae] with x hx
    simp only [K, ← hx]; exact hφD x
  have hfeas := mix_feas M p K hK hKp hKf
  calc M.Jbarstar p ≤ seqCost M (fun k => p.bind fun x => K x k) := by
        rw [Jbarstar_eq_iInf]; exact iInf₂_le _ hfeas
    _ = DupacovaWets.Consistency.expect p (fun x => seqCost M (K x)) :=
        seqCost_mix M hcase p K hK hKp (fun k => by
          filter_upwards [hKf] with x hx; exact hx.compl_Γ k)
    _ ≤ DupacovaWets.Consistency.expect p (approxF M.Jstar n) := by
        refine expect_mono_ae p ?_
        filter_upwards [hφae] with x hx
        have hKx : K x = enc (φ x) := by simp only [K, ← hx]
        rw [hKx]
        unfold approxF
        split_ifs with h
        · have := (hφb x).2 h
          rwa [show (-1 / ε : ℝ) = -((n : ℝ) + 1) by rw [hε]; field_simp] at this
        · exact (hφb x).1 h

/-- **Proposition 9.5** (Polish version). -/
theorem Jbarstar_eq_expect_Jstar' (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD)
    (p : Measure S) [IsProbabilityMeasure p] :
    M.Jbarstar p = DupacovaWets.Consistency.expect p M.Jstar :=
  le_antisymm (Jbarstar_le_expect_Jstar M hcase p) (expect_Jstar_le_Jbarstar M hcase p)

end BSDev

-- ===== H =====

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Set

namespace BSDev

open BertsekasShreve.BorelInfinite

/-! ### Analytic sets depend only on the Borel structure -/

lemma analyticSet_transfer {α : Type*} [m : MeasurableSpace α] [StandardBorelSpace α]
    {τ1 τ2 : TopologicalSpace α} (h1 : @BorelSpace α τ1 m) (h2 : @BorelSpace α τ2 m)
    (hs2 : @SecondCountableTopology α τ2) {A : Set α} (hA : @AnalyticSet α τ1 A) :
    @AnalyticSet α τ2 A := by
  rw [@analyticSet_iff_exists_polishSpace_range α τ1] at hA
  obtain ⟨β, hβ, hβp, f, hf, rfl⟩ := hA
  letI : MeasurableSpace β := @borel β hβ
  haveI : @BorelSpace β hβ _ := ⟨rfl⟩
  haveI : StandardBorelSpace β := @standardBorel_of_polish β _ hβ _ hβp
  have hfm : Measurable f := by
    haveI : @OpensMeasurableSpace α τ1 m := @BorelSpace.opensMeasurable α τ1 m h1
    exact @Continuous.measurable _ _ hβ _ _ τ1 m _ f hf
  letI : TopologicalSpace α := τ2
  haveI : OpensMeasurableSpace α := @BorelSpace.opensMeasurable α τ2 m h2
  have := MeasurableSet.analyticSet_image (f := f) (s := Set.univ) MeasurableSet.univ hfm
  rwa [Set.image_univ] at this

lemma standardBorel_of_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (e : X ≃ᵐ Y) : StandardBorelSpace X := by
  letI := upgradeStandardBorel Y
  let τX : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  refine ⟨⟨τX, @BorelSpace.mk X τX _ ?_, ?_⟩⟩
  · rw [borel_comap, ← eq_borel_upgradeStandardBorel Y, e.measurableEmbedding.comap_eq]
  · letI : TopologicalSpace X := τX
    have hemb : Topology.IsClosedEmbedding e := by
      refine ⟨⟨⟨rfl⟩, e.injective⟩, ?_⟩
      rw [e.surjective.range_eq]; exact isClosed_univ
    exact hemb.polishSpace

universe u

lemma secondCountable_of_isBorel {X : Type u} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] : SecondCountableTopology X := by
  obtain ⟨Z, _, _, _, B, _, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  exact e.isEmbedding.secondCountableTopology

lemma standardBorel_of_isBorel {X : Type u} [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] [MeasurableSpace X] [BorelSpace X] :
    StandardBorelSpace X := by
  obtain ⟨Z, i1, i2, i3, B, hB, ⟨e⟩⟩ :=
    BertsekasShreve.AnalyticSelection.IsBorelSpace.exists_homeomorph_borel (X := X)
  letI : MeasurableSpace Z := borel Z
  haveI : BorelSpace Z := ⟨rfl⟩
  haveI : StandardBorelSpace B := MeasurableSet.standardBorel hB
  exact standardBorel_of_equiv e.toMeasurableEquiv

/-- every Borel space carries a finer-or-not Polish topology with the same Borel sets -/
lemma exists_polish_topology (X : Type u) [TopologicalSpace X]
    [BertsekasShreve.AnalyticSelection.IsBorelSpace X] [m : MeasurableSpace X] [BorelSpace X] :
    ∃ τ' : TopologicalSpace X, @PolishSpace X τ' ∧ @BorelSpace X τ' m := by
  haveI := standardBorel_of_isBorel (X := X)
  obtain ⟨τ', hb, hp⟩ := (inferInstance : StandardBorelSpace X).polish
  exact ⟨τ', hp, hb⟩

section transport

variable {S C W : Type*} [mS : MeasurableSpace S] [mC : MeasurableSpace C] [mW : MeasurableSpace W]

/-- the same model, seen through other (Borel-compatible) topologies -/
def transportModel {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC')) :
    @Model S C W τS' mS τC' mC mW where
  U := @Model.U S C W τS mS τC mC mW M
  U_nonempty := @Model.U_nonempty S C W τS mS τC mC mW M
  graph_analytic := analyticSet_transfer h1 h2 hs2 (@Model.graph_analytic S C W τS mS τC mC mW M)
  p := @Model.p S C W τS mS τC mC mW M
  p_markov := @Model.p_markov S C W τS mS τC mC mW M
  f := @Model.f S C W τS mS τC mC mW M
  f_measurable := @Model.f_measurable S C W τS mS τC mC mW M
  α := @Model.α S C W τS mS τC mC mW M
  α_pos := @Model.α_pos S C W τS mS τC mC mW M
  g := @Model.g S C W τS mS τC mC mW M
  g_lowerSemianalytic :=
    ⟨analyticSet_transfer h1 h2 hs2 (@Model.g_lowerSemianalytic S C W τS mS τC mC mW M).1,
      fun c => analyticSet_transfer h1 h2 hs2
        ((@Model.g_lowerSemianalytic S C W τS mS τC mC mW M).2 c)⟩

/-- transport of policies -/
def policyTransport {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC'))
    (π : @Model.Policy S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2)) :
    @Model.Policy S C W τS mS τC mC mW M :=
  @Model.Policy.mk S C W τS mS τC mC mW M
    (@Model.Policy.μ S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) π)
    (@Model.Policy.admissible S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) π)

lemma policyTransport_jointLaw {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC'))
    (π : @Model.Policy S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2)) (p : Measure S) :
    ∀ k, @Model.Policy.jointLaw S C W τS mS τC mC mW M (policyTransport M h1 h2 hs2 π) p k =
      @Model.Policy.jointLaw S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) π p k
  | 0 => by simp only [Model.Policy.jointLaw]; rfl
  | k + 1 => by
    simp only [Model.Policy.jointLaw]
    rw [policyTransport_jointLaw M h1 h2 hs2 π p k]
    rfl

/-- transport of DM policies -/
def dpolicyTransport {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC'))
    (π : @Model.DPolicy S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2)) :
    @Model.DPolicy S C W τS mS τC mC mW M :=
  @Model.DPolicy.mk S C W τS mS τC mC mW M
    (@Model.DPolicy.μ S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) π)
    (@Model.DPolicy.admissible S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) π)

lemma dpolicyTransport_state {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC'))
    (π : @Model.DPolicy S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2)) (p : Measure S) :
    ∀ k, @Model.DPolicy.state S C W τS mS τC mC mW M (dpolicyTransport M h1 h2 hs2 π) p k =
      @Model.DPolicy.state S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) π p k
  | 0 => by simp only [Model.DPolicy.state]
  | k + 1 => by
    simp only [Model.DPolicy.state]
    rw [dpolicyTransport_state M h1 h2 hs2 π p k]
    rfl

lemma transportModel_Jstar {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC')) :
    @Model.Jstar S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) =
      @Model.Jstar S C W τS mS τC mC mW M := by
  funext x
  let M' := transportModel (W := W) M h1 h2 hs2
  let e : @Model.Policy S C W τS' mS τC' mC mW M' ≃ @Model.Policy S C W τS mS τC mC mW M :=
    { toFun := policyTransport M h1 h2 hs2
      invFun := fun π => @Model.Policy.mk S C W τS' mS τC' mC mW M'
        (@Model.Policy.μ S C W τS mS τC mC mW M π)
        (@Model.Policy.admissible S C W τS mS τC mC mW M π)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Model.Jstar
  refine e.iInf_congr fun π => ?_
  show @Model.Policy.cost S C W τS mS τC mC mW M (policyTransport M h1 h2 hs2 π) x = _
  simp only [Model.Policy.cost, Model.Policy.q, policyTransport_jointLaw]
  rfl

lemma transportModel_Jbarstar {τS τS' : TopologicalSpace S} {τC τC' : TopologicalSpace C}
    (M : @Model S C W τS mS τC mC mW) [StandardBorelSpace S] [StandardBorelSpace C]
    (h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _)
    (h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _)
    (hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC')) :
    @Model.Jbarstar S C W τS' mS τC' mC mW (transportModel M h1 h2 hs2) =
      @Model.Jbarstar S C W τS mS τC mC mW M := by
  funext p
  let M' := transportModel (W := W) M h1 h2 hs2
  let e : @Model.DPolicy S C W τS' mS τC' mC mW M' ≃ @Model.DPolicy S C W τS mS τC mC mW M :=
    { toFun := dpolicyTransport M h1 h2 hs2
      invFun := fun π => @Model.DPolicy.mk S C W τS' mS τC' mC mW M'
        (@Model.DPolicy.μ S C W τS mS τC mC mW M π)
        (@Model.DPolicy.admissible S C W τS mS τC mC mW M π)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Model.Jbarstar
  refine e.iInf_congr fun π => ?_
  show @Model.DPolicy.cost S C W τS mS τC mC mW M (dpolicyTransport M h1 h2 hs2 π) p = _
  simp only [Model.DPolicy.cost, Model.DPolicy.ctrl, dpolicyTransport_state]
  rfl

end transport

section leaves

variable {S C W : Type*}
    [τS : TopologicalSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [mS : MeasurableSpace S]
    [bS : BorelSpace S] [Nonempty S]
    [τC : TopologicalSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [mC : MeasurableSpace C]
    [bC : BorelSpace C] [Nonempty C]
    [τW : TopologicalSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [mW : MeasurableSpace W]
    [BorelSpace W] [Nonempty W]

theorem Jstar_lowerSemianalytic_borel (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD) :
    IsLowerSemianalyticFun M.Jstar := by
  haveI := standardBorel_of_isBorel (X := S)
  haveI := standardBorel_of_isBorel (X := C)
  haveI := secondCountable_of_isBorel (X := S)
  haveI := secondCountable_of_isBorel (X := C)
  obtain ⟨τS', hSp, hSb⟩ := exists_polish_topology S
  obtain ⟨τC', hCp, hCb⟩ := exists_polish_topology C
  have h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _ := inferInstance
  have hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC') := by
    letI := τS'; letI := τC'; infer_instance
  have h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _ := by
    letI := τS'; letI := τC'; infer_instance
  have key := @Jstar_lsa S C W τS' hSp mS hSb τC' hCp mC hCb mW (transportModel M h1 h2 hs2) hcase
  rw [transportModel_Jstar] at key
  have hs1 : @SecondCountableTopology S τS := inferInstance
  exact ⟨analyticSet_transfer hSb bS hs1 key.1, fun c => analyticSet_transfer hSb bS hs1 (key.2 c)⟩

theorem Jbarstar_eq_expect_Jstar_borel (M : Model S C W) (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD)
    (p : Measure S) [IsProbabilityMeasure p] :
    M.Jbarstar p = DupacovaWets.Consistency.expect p M.Jstar := by
  haveI := standardBorel_of_isBorel (X := S)
  haveI := standardBorel_of_isBorel (X := C)
  haveI := secondCountable_of_isBorel (X := S)
  haveI := secondCountable_of_isBorel (X := C)
  obtain ⟨τS', hSp, hSb⟩ := exists_polish_topology S
  obtain ⟨τC', hCp, hCb⟩ := exists_polish_topology C
  have h1 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS τC) _ := inferInstance
  have hs2 : @SecondCountableTopology (S × C) (@instTopologicalSpaceProd S C τS' τC') := by
    letI := τS'; letI := τC'; infer_instance
  have h2 : @BorelSpace (S × C) (@instTopologicalSpaceProd S C τS' τC') _ := by
    letI := τS'; letI := τC'; infer_instance
  have key := @Jbarstar_eq_expect_Jstar' S C W τS' hSp mS hSb τC' hCp mC hCb mW
    (transportModel M h1 h2 hs2) hcase p _
  rw [transportModel_Jstar, transportModel_Jbarstar] at key
  exact key

end leaves


end BSDev


theorem solution {S C W : Type*}
    [TopologicalSpace S] [BertsekasShreve.AnalyticSelection.IsBorelSpace S] [MeasurableSpace S] [BorelSpace S] [Nonempty S]
    [TopologicalSpace C] [BertsekasShreve.AnalyticSelection.IsBorelSpace C] [MeasurableSpace C] [BorelSpace C] [Nonempty C]
    [TopologicalSpace W] [BertsekasShreve.AnalyticSelection.IsBorelSpace W] [MeasurableSpace W] [BorelSpace W] [Nonempty W]
    (M : BertsekasShreve.BorelInfinite.Model S C W)
    (hcase : M.CaseP ∨ M.CaseN ∨ M.CaseD) (p : MeasureTheory.Measure S)
    [MeasureTheory.IsProbabilityMeasure p] :
    M.Jbarstar p = DupacovaWets.Consistency.expect p M.Jstar :=
  BSDev.Jbarstar_eq_expect_Jstar_borel M hcase p
