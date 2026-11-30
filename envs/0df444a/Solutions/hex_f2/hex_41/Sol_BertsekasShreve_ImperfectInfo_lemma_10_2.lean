-- Prove2me | solution 1 for BertsekasShreve.ImperfectInfo.lemma_10_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T08:26:55.311496+00:00
-- url     : https://prove2.me/submissions/70e24635-8296-4bda-865e-89e6a860d7e5

import Mathlib
import Definitions.hex_22.hex_51.Def_BertsekasShreve_ImperfectInfo_Foundations
import Definitions.hex_ae.hex_58.Def_BertsekasShreve_ImperfectInfo_SufficientStatistic
import Theorems.hex_1f.hex_43.Thm_BertsekasShreve_AnalyticSelection_analytic_universallyMeasurable
import Theorems.hex_7e.hex_43.Thm_BertsekasShreve_AnalyticSelection_jankov_von_neumann
-- ===== HL1 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

/-- A countable π-system generating a countably generated σ-algebra. -/
theorem exists_countable_piSystem (β : Type) [m : MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] :
    ∃ S : Set (Set β), S.Countable ∧ IsPiSystem S ∧ m = MeasurableSpace.generateFrom S ∧
      ∀ s ∈ S, MeasurableSet s := by
  classical
  set T := MeasurableSpace.countableGeneratingSet β
  have hT : T.Countable := MeasurableSpace.countable_countableGeneratingSet
  have hTne : T.Nonempty := ⟨∅, MeasurableSpace.empty_mem_countableGeneratingSet⟩
  obtain ⟨e, he⟩ := hT.exists_eq_range hTne
  have hTm : ∀ t ∈ T, MeasurableSet t := fun t ht =>
    (MeasurableSpace.generateFrom_countableGeneratingSet (α := β)) ▸
      MeasurableSpace.measurableSet_generateFrom ht
  refine ⟨range (fun F : Finset ℕ => ⋂ i ∈ F, e i), countable_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _
    refine ⟨F ∪ G, ?_⟩
    ext x; simp only [mem_iInter, mem_inter_iff, Finset.mem_union]
    constructor
    · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
    · rintro ⟨h1, h2⟩ i (hi | hi)
      exacts [h1 i hi, h2 i hi]
  · apply le_antisymm
    · conv_lhs => rw [← MeasurableSpace.generateFrom_countableGeneratingSet (α := β)]
      apply MeasurableSpace.generateFrom_mono
      intro t ht
      have ht' : t ∈ range e := he ▸ ht
      obtain ⟨i, rfl⟩ := ht'
      exact ⟨{i}, by simp⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨F, rfl⟩
      refine Finset.measurableSet_biInter F fun i _ => hTm _ ?_
      rw [he]; exact mem_range_self i
  · rintro _ ⟨F, rfl⟩
    exact Finset.measurableSet_biInter F fun i _ => hTm _ (he ▸ mem_range_self i)

/-- A family of probability measures whose evaluations are null measurable has a measurable
(Markov kernel) modification. -/
theorem exists_kernel_ae_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β] [Nonempty β]
    (ν : Measure α) (f : α → Measure β) (hprob : ∀ a, IsProbabilityMeasure (f a))
    (hf : ∀ D : Set β, MeasurableSet D → NullMeasurable (fun a => f a D) ν) :
    ∃ κ : Kernel α β, IsMarkovKernel κ ∧ ∀ᵐ a ∂ν, κ a = f a := by
  classical
  obtain ⟨S, hSc, hSpi, hgen, hSm⟩ := exists_countable_piSystem β
  have hg : ∀ s : S, ∃ g : α → ℝ≥0∞, Measurable g ∧ (fun a => f a s) =ᵐ[ν] g := fun s =>
    let h := (hf s (hSm s s.2)).aemeasurable
    ⟨h.mk _, h.measurable_mk, h.ae_eq_mk⟩
  choose g hgm hge using hg
  have : Countable S := hSc.to_subtype
  have hN : ν (⋃ s : S, {a | f a s ≠ g s a}) = 0 :=
    measure_iUnion_null fun s => hge s
  obtain ⟨E, hNE, hEm, hE0⟩ := exists_measurable_superset_of_null hN
  obtain ⟨b0⟩ := ‹Nonempty β›
  let F : α → Measure β := fun a => if a ∈ E then Measure.dirac b0 else f a
  have hFprob : ∀ a, IsProbabilityMeasure (F a) := fun a => by
    simp only [F]; split_ifs
    · infer_instance
    · exact hprob a
  have hFm : Measurable F := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure hgen hSpi ?_
    intro s hs
    have : (fun a => F a s) = E.piecewise (fun _ => Measure.dirac b0 s) (g ⟨s, hs⟩) := by
      funext a
      by_cases ha : a ∈ E
      · simp [F, ha]
      · simp only [F, ha, if_false, Set.piecewise_eq_of_notMem _ _ _ ha]
        by_contra hne
        exact ha (hNE (mem_iUnion.2 ⟨⟨s, hs⟩, hne⟩))
    rw [this]
    exact Measurable.piecewise hEm measurable_const (hgm _)
  refine ⟨⟨F, hFm⟩, ⟨fun a => hFprob a⟩, ?_⟩
  have : ∀ᵐ a ∂ν, a ∉ E := measure_eq_zero_iff_ae_notMem.1 hE0
  filter_upwards [this] with a ha
  show F a = f a
  simp [F, ha]

end BertsekasShreve.ImperfectInfo.HL

-- ===== HL2 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {X : ℕ → Type} {C : Type} [∀ j, MeasurableSpace (X j)] [MeasurableSpace C]

/-! ### Measurability of the history maps -/

theorem measurable_snocX {n : ℕ} :
    Measurable (fun p : StateSeq X n × X (n + 1) =>
      (Fin.snoc (α := fun m : Fin (n + 2) => X m) p.1 p.2 : StateSeq X (n + 1))) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

theorem measurable_snocC {n : ℕ} :
    Measurable (fun p : (Fin (n + 1) → C) × C =>
      (Fin.snoc (α := fun _ : Fin (n + 2) => C) p.1 p.2 : Fin (n + 2) → C)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

@[fun_prop] theorem measurable_state {n : ℕ} : Measurable (fun h : Hist X C n => h.state) :=
  (measurable_pi_apply _).comp measurable_fst

@[fun_prop] theorem measurable_control {n : ℕ} : Measurable (fun h : Hist X C n => h.control) :=
  (measurable_pi_apply _).comp measurable_snd

@[fun_prop] theorem measurable_prefix {n : ℕ} :
    Measurable (fun h : Hist X C (n + 1) => h.prefix) :=
  (measurable_pi_lambda _ fun m => (measurable_pi_apply _).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun m => (measurable_pi_apply _).comp measurable_snd)

@[fun_prop] theorem measurable_obs {n : ℕ} : Measurable (fun h : Hist X C n => h.obs) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun m => (measurable_pi_apply _).comp measurable_snd)

@[fun_prop] theorem measurable_extend {n : ℕ} :
    Measurable (fun p : Hist X C n × X (n + 1) => p.1.extend p.2) :=
  (measurable_snocX.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

@[fun_prop] theorem measurable_obsInit : Measurable (fun y : X 0 => (Obs.init y : Obs X C 0)) := by
  refine Measurable.prodMk ?_ measurable_const
  refine measurable_pi_lambda _ fun i => ?_
  have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
  subst this
  simp only [Obs.init, Fin.snoc_last]
  exact measurable_id

/-- glue a history of stages `0..n` with the next state and control. -/
def snocH {n : ℕ} (z : (Hist X C n × X (n + 1)) × C) : Hist X C (n + 1) :=
  (Fin.snoc (α := fun m : Fin (n + 2) => X m) z.1.1.1 z.1.2, Fin.snoc (α := fun _ => C) z.1.1.2 z.2)

/-- split a history of stages `0..n+1`. -/
def splitH {n : ℕ} (h : Hist X C (n + 1)) : (Hist X C n × X (n + 1)) × C :=
  ((h.prefix, h.state), h.control)

@[fun_prop] theorem measurable_snocH {n : ℕ} : Measurable (snocH (X := X) (C := C) (n := n)) :=
  (measurable_snocX.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst))).prodMk
    (measurable_snocC.comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd))

@[fun_prop] theorem measurable_splitH {n : ℕ} : Measurable (splitH (X := X) (C := C) (n := n)) :=
  (measurable_prefix.prodMk measurable_state).prodMk measurable_control

@[simp] theorem prefix_snocH {n : ℕ} (z : (Hist X C n × X (n + 1)) × C) :
    (snocH z).prefix = z.1.1 := by
  simp [snocH, Hist.prefix]

@[simp] theorem state_snocH {n : ℕ} (z : (Hist X C n × X (n + 1)) × C) :
    (snocH z).state = z.1.2 := by
  simp [snocH, Hist.state]

@[simp] theorem control_snocH {n : ℕ} (z : (Hist X C n × X (n + 1)) × C) :
    (snocH z).control = z.2 := by
  simp [snocH, Hist.control]

@[simp] theorem obs_snocH {n : ℕ} (z : (Hist X C n × X (n + 1)) × C) :
    (snocH z).obs = z.1.1.extend z.1.2 := by
  simp [snocH, Hist.obs, Hist.extend]

theorem snocH_splitH {n : ℕ} (h : Hist X C (n + 1)) : snocH (splitH h) = h := by
  obtain ⟨a, b⟩ := h
  simp only [snocH, splitH, Hist.prefix, Hist.state, Hist.control, Prod.mk.injEq]
  exact ⟨Fin.snoc_init_self (α := fun m : Fin (n + 2) => X m) a,
    Fin.snoc_init_self (α := fun _ => C) b⟩

theorem splitH_snocH {n : ℕ} (z : (Hist X C n × X (n + 1)) × C) : splitH (snocH z) = z := by
  simp [splitH]

/-- stage-0 glue. -/
def snoc0 (z : X 0 × C) : Hist X C 0 := ((Obs.init (C := C) z.1).1, fun _ => z.2)

def split0 (h : Hist X C 0) : X 0 × C := (h.state, h.control)

@[fun_prop] theorem measurable_snoc0 : Measurable (snoc0 (X := X) (C := C)) :=
  ((measurable_fst.comp (measurable_obsInit (C := C))).comp measurable_fst).prodMk
    (measurable_pi_lambda _ fun _ => measurable_snd)

@[fun_prop] theorem measurable_split0 : Measurable (split0 (X := X) (C := C)) :=
  measurable_state.prodMk measurable_control

@[simp] theorem state_snoc0 (z : X 0 × C) : (snoc0 z).state = z.1 := rfl

@[simp] theorem control_snoc0 (z : X 0 × C) : (snoc0 z).control = z.2 := by
  simp [snoc0, Hist.control]

theorem snoc0_split0 (h : Hist X C 0) : snoc0 (split0 h) = h := by
  obtain ⟨a, b⟩ := h
  simp only [snoc0, split0, Hist.state, Hist.control, Obs.init, Prod.mk.injEq]
  constructor
  · funext i
    have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst this; rfl
  · funext i
    have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst this; rfl

theorem obs_zero_eq (h : Hist X C 0) : h.obs = Obs.init h.state := by
  obtain ⟨a, b⟩ := h
  simp only [Hist.obs, Obs.init, Hist.state, Prod.mk.injEq]
  constructor
  · funext i
    have : i = Fin.last 0 := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst this; rfl
  · funext i; exact i.elim0

/-! ### Universal measurability of the control kernels -/

/-- The evaluations of the control kernels are null measurable for every probability measure. -/
def UMFam (μ : (n : ℕ) → Obs X C n → Measure C) : Prop :=
  ∀ n (ρ : Measure (Obs X C n)), IsProbabilityMeasure ρ →
    ∀ D : Set C, MeasurableSet D → NullMeasurable (fun o => μ n o D) ρ

theorem UMFam.comp {μ : (n : ℕ) → Obs X C n → Measure C} (hμ : UMFam μ) (n : ℕ)
    {β : Type} [MeasurableSpace β] {g : β → Obs X C n} (hg : Measurable g) (ρ : Measure β)
    [IsProbabilityMeasure ρ] (D : Set C) (hD : MeasurableSet D) :
    NullMeasurable (fun b => μ n (g b) D) ρ := by
  have : IsProbabilityMeasure (ρ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  exact (hμ n (ρ.map g) this D hD).comp_quasiMeasurePreserving
    ⟨hg, Measure.AbsolutelyContinuous.rfl⟩

/-! ### The history laws -/

variable (q : Measure (X 0)) (t : (j : ℕ) → Kernel (X j × C) (X (j + 1)))
  (μ : (n : ℕ) → Obs X C n → Measure C)

/-- the one-step transition from a history. -/
noncomputable def tk (n : ℕ) : Kernel (Hist X C n) (X (n + 1)) :=
  (t n).comap (fun h => (h.state, h.control)) (by fun_prop)

theorem tk_apply (n : ℕ) (h : Hist X C n) : tk t n h = t n (h.state, h.control) := rfl

instance tk_markov (n : ℕ) [IsMarkovKernel (t n)] : IsMarkovKernel (tk t n) := by
  unfold tk; infer_instance

/-- rectangle values of `ν ⊗ κ'` for a modification `κ'` of the control kernel. -/
theorem compProd_rect_succ (n : ℕ) (P : Measure (Hist X C n)) [IsProbabilityMeasure P]
    [IsMarkovKernel (t n)] (κ : Kernel (Hist X C n × X (n + 1)) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂(P ⊗ₘ tk t n), κ x = μ (n + 1) (x.1.extend x.2))
    {E : Set (Hist X C n)} {A : Set (X (n + 1))} {D : Set C}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hD : MeasurableSet D) :
    ((P ⊗ₘ tk t n) ⊗ₘ κ) ((E ×ˢ A) ×ˢ D) =
      ∫⁻ h in E, (∫⁻ y in A, μ (n + 1) (h.extend y) D ∂(t n (h.state, h.control))) ∂P := by
  rw [Measure.compProd_apply_prod (hE.prod hA) hD,
    Measure.setLIntegral_compProd (Kernel.measurable_coe κ hD) hE hA]
  have h2 := Measure.ae_ae_of_ae_compProd hκ
  refine setLIntegral_congr_fun_ae hE ?_
  filter_upwards [h2] with h hh _
  refine setLIntegral_congr_fun_ae hA ?_
  filter_upwards [hh] with y hy _
  rw [hy]

theorem compProd_rect_zero (Q : Measure (X 0)) [IsProbabilityMeasure Q]
    (κ : Kernel (X 0) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ y ∂Q, κ y = μ 0 (Obs.init y))
    {A : Set (X 0)} {D : Set C} (hA : MeasurableSet A) (hD : MeasurableSet D) :
    (Q ⊗ₘ κ) (A ×ˢ D) = ∫⁻ y in A, μ 0 (Obs.init y) D ∂Q := by
  rw [Measure.compProd_apply_prod hA hD]
  refine setLIntegral_congr_fun_ae hA ?_
  filter_upwards [hκ] with y hy _
  rw [hy]

variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem histLaw_zero_spec [IsProbabilityMeasure q]
    (hμp : ∀ n o, IsProbabilityMeasure (μ n o)) (hμ : UMFam μ) :
    IsProbabilityMeasure (histLaw q t μ 0) ∧
      ∀ (A : Set (X 0)) (D : Set C), MeasurableSet A → MeasurableSet D →
        histLaw q t μ 0 {h | h.state ∈ A ∧ h.control ∈ D} = ∫⁻ y in A, μ 0 (Obs.init y) D ∂q := by
  have hex : ∃ P : Measure (Hist X C 0), IsProbabilityMeasure P ∧
      ∀ (A : Set (X 0)) (D : Set C), MeasurableSet A → MeasurableSet D →
        P {h | h.state ∈ A ∧ h.control ∈ D} = ∫⁻ y in A, μ 0 (Obs.init y) D ∂q := by
    obtain ⟨κ, hκm, hκ⟩ := exists_kernel_ae_eq q (fun y => μ 0 (Obs.init y)) (fun y => hμp 0 _)
      (fun D hD => hμ.comp 0 measurable_obsInit q D hD)
    refine ⟨(q ⊗ₘ κ).map snoc0, Measure.isProbabilityMeasure_map measurable_snoc0.aemeasurable,
      fun A D hA hD => ?_⟩
    rw [Measure.map_apply (s := {h : Hist X C 0 | h.state ∈ A ∧ h.control ∈ D}) measurable_snoc0
      (by exact (measurable_state hA).inter (measurable_control hD))]
    rw [← compProd_rect_zero μ q κ hκ hA hD]
    rfl
  rw [histLaw, dif_pos hex]
  exact hex.choose_spec

theorem histLaw_succ_spec (n : ℕ) [IsProbabilityMeasure (histLaw q t μ n)] [IsMarkovKernel (t n)]
    (hμp : ∀ n o, IsProbabilityMeasure (μ n o)) (hμ : UMFam μ) :
    IsProbabilityMeasure (histLaw q t μ (n + 1)) ∧
      ∀ (E : Set (Hist X C n)) (A : Set (X (n + 1))) (D : Set C),
          MeasurableSet E → MeasurableSet A → MeasurableSet D →
          histLaw q t μ (n + 1) {h | h.prefix ∈ E ∧ h.state ∈ A ∧ h.control ∈ D} =
            ∫⁻ h in E, (∫⁻ y in A, μ (n + 1) (h.extend y) D ∂(t n (h.state, h.control)))
              ∂(histLaw q t μ n) := by
  have hex : ∃ P : Measure (Hist X C (n + 1)), IsProbabilityMeasure P ∧
      ∀ (E : Set (Hist X C n)) (A : Set (X (n + 1))) (D : Set C),
          MeasurableSet E → MeasurableSet A → MeasurableSet D →
          P {h | h.prefix ∈ E ∧ h.state ∈ A ∧ h.control ∈ D} =
            ∫⁻ h in E, (∫⁻ y in A, μ (n + 1) (h.extend y) D ∂(t n (h.state, h.control)))
              ∂(histLaw q t μ n) := by
    obtain ⟨κ, hκm, hκ⟩ := exists_kernel_ae_eq (histLaw q t μ n ⊗ₘ tk t n)
      (fun x => μ (n + 1) (x.1.extend x.2)) (fun x => hμp _ _)
      (fun D hD => hμ.comp (n + 1) measurable_extend _ D hD)
    refine ⟨((histLaw q t μ n ⊗ₘ tk t n) ⊗ₘ κ).map snocH,
      Measure.isProbabilityMeasure_map measurable_snocH.aemeasurable, fun E A D hE hA hD => ?_⟩
    rw [Measure.map_apply (s := {h : Hist X C (n + 1) | h.prefix ∈ E ∧ h.state ∈ A ∧ h.control ∈ D})
      measurable_snocH
      (by exact (measurable_prefix hE).inter ((measurable_state hA).inter (measurable_control hD)))]
    rw [← compProd_rect_succ t μ n _ κ hκ hE hA hD]
    congr 1
    ext z; simp [and_assoc]
  rw [histLaw, dif_pos hex]
  exact hex.choose_spec

end BertsekasShreve.ImperfectInfo.HL

-- ===== HL3 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- pushing a compProd forward along `g × id`. -/
theorem compProd_map_prodMap {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure α) [IsFiniteMeasure ν] {g : α → β} (hg : Measurable g)
    (κ' : Kernel α γ) [IsMarkovKernel κ'] (κ : Kernel β γ) [IsMarkovKernel κ]
    (h : ∀ᵐ a ∂ν, κ' a = κ (g a)) :
    (ν ⊗ₘ κ').map (Prod.map g id) = (ν.map g) ⊗ₘ κ := by
  refine Measure.ext_prod fun {s u} hs hu => ?_
  rw [Measure.map_apply (hg.prodMap measurable_id) (hs.prod hu)]
  have : Prod.map g id ⁻¹' (s ×ˢ u) = (g ⁻¹' s) ×ˢ u := by ext; simp
  rw [this, Measure.compProd_apply_prod (hg hs) hu, Measure.compProd_apply_prod hs hu,
    setLIntegral_map hs (Kernel.measurable_coe κ hu) hg]
  refine setLIntegral_congr_fun_ae (hg hs) ?_
  filter_upwards [h] with a ha _
  rw [ha]

/-- an a.e.-version along a pushforward. -/
theorem ae_comp_of_ae_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α}
    {g : α → β} (hg : Measurable g) {p : β → Prop} (h : ∀ᵐ b ∂(ν.map g), p b) :
    ∀ᵐ a ∂ν, p (g a) := ae_of_ae_map hg.aemeasurable h

variable {X : ℕ → Type} {C : Type} [∀ j, MeasurableSpace (X j)] [MeasurableSpace C]
variable (q : Measure (X 0)) (t : (j : ℕ) → Kernel (X j × C) (X (j + 1)))
  (μ : (n : ℕ) → Obs X C n → Measure C)

/-- standing hypotheses for the history laws up to stage `n`. -/
structure Good (n : ℕ) : Prop where
  q_prob : IsProbabilityMeasure q
  t_markov : ∀ j < n, IsMarkovKernel (t j)
  μ_prob : ∀ m o, IsProbabilityMeasure (μ m o)
  μ_um : UMFam μ

variable {q t μ} [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem Good.mono {n m : ℕ} (hG : Good q t μ n) (hm : m ≤ n) : Good q t μ m :=
  ⟨hG.q_prob, fun j hj => hG.t_markov j (by omega), hG.μ_prob, hG.μ_um⟩

theorem Good.prob {n : ℕ} (hG : Good q t μ n) : ∀ m ≤ n, IsProbabilityMeasure (histLaw q t μ m)
  | 0, _ => by
    haveI := hG.q_prob
    exact (histLaw_zero_spec q t μ hG.μ_prob hG.μ_um).1
  | m + 1, hm => by
    haveI := hG.prob m (by omega)
    haveI := hG.t_markov m (by omega)
    exact (histLaw_succ_spec q t μ m hG.μ_prob hG.μ_um).1

theorem Good.exists_kernel_zero {n : ℕ} (hG : Good q t μ n) :
    ∃ κ : Kernel (X 0) C, IsMarkovKernel κ ∧ ∀ᵐ y ∂q, κ y = μ 0 (Obs.init y) := by
  haveI := hG.q_prob
  exact exists_kernel_ae_eq q (fun y => μ 0 (Obs.init y)) (fun y => hG.μ_prob 0 _)
      (fun D hD => hG.μ_um.comp 0 measurable_obsInit q D hD)

theorem Good.map_zero {n : ℕ} (hG : Good q t μ n) (κ : Kernel (X 0) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ y ∂q, κ y = μ 0 (Obs.init y)) :
    (histLaw q t μ 0).map split0 = q ⊗ₘ κ := by
  haveI := hG.q_prob
  haveI := hG.prob 0 (Nat.zero_le _)
  refine Measure.ext_prod fun {A D} hA hD => ?_
  rw [Measure.map_apply (by fun_prop) (hA.prod hD), compProd_rect_zero μ q κ hκ hA hD,
    ← (histLaw_zero_spec q t μ hG.μ_prob hG.μ_um).2 A D hA hD]
  rfl

theorem Good.exists_kernel_succ {n m : ℕ} (hG : Good q t μ n) (hm : m + 1 ≤ n) :
    ∃ κ : Kernel (Hist X C m × X (m + 1)) C, IsMarkovKernel κ ∧
      ∀ᵐ x ∂(histLaw q t μ m ⊗ₘ tk t m), κ x = μ (m + 1) (x.1.extend x.2) := by
  haveI := hG.prob m (by omega)
  haveI := hG.t_markov m (by omega)
  exact exists_kernel_ae_eq _ (fun x : Hist X C m × X (m + 1) => μ (m + 1) (x.1.extend x.2)) (fun x => hG.μ_prob _ _)
      (fun D hD => hG.μ_um.comp (m + 1) measurable_extend _ D hD)

theorem Good.map_succ {n m : ℕ} (hG : Good q t μ n) (hm : m + 1 ≤ n)
    (κ : Kernel (Hist X C m × X (m + 1)) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂(histLaw q t μ m ⊗ₘ tk t m), κ x = μ (m + 1) (x.1.extend x.2)) :
    (histLaw q t μ (m + 1)).map splitH = (histLaw q t μ m ⊗ₘ tk t m) ⊗ₘ κ := by
  haveI := hG.prob m (by omega)
  haveI := hG.prob (m + 1) hm
  haveI := hG.t_markov m (by omega)
  refine Measure.ext_prod₃_iff'.2 fun {E A D} hE hA hD => ?_
  rw [Measure.map_apply (by fun_prop) ((hE.prod hA).prod hD), compProd_rect_succ t μ m _ κ hκ hE hA hD,
    ← (histLaw_succ_spec q t μ m hG.μ_prob hG.μ_um).2 E A D hE hA hD]
  congr 1
  ext h; simp [splitH, and_assoc]

theorem Good.eq_map_succ {n m : ℕ} (hG : Good q t μ n) (hm : m + 1 ≤ n)
    (κ : Kernel (Hist X C m × X (m + 1)) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ x ∂(histLaw q t μ m ⊗ₘ tk t m), κ x = μ (m + 1) (x.1.extend x.2)) :
    histLaw q t μ (m + 1) = ((histLaw q t μ m ⊗ₘ tk t m) ⊗ₘ κ).map snocH := by
  rw [← hG.map_succ hm κ hκ, Measure.map_map (by fun_prop) (by fun_prop)]
  have : snocH ∘ splitH = (id : Hist X C (m + 1) → _) := funext snocH_splitH
  rw [this, Measure.map_id]

theorem Good.eq_map_zero {n : ℕ} (hG : Good q t μ n) (κ : Kernel (X 0) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ y ∂q, κ y = μ 0 (Obs.init y)) :
    histLaw q t μ 0 = (q ⊗ₘ κ).map snoc0 := by
  rw [← hG.map_zero κ hκ, Measure.map_map (by fun_prop) (by fun_prop)]
  have : snoc0 ∘ split0 = (id : Hist X C 0 → _) := funext snoc0_split0
  rw [this, Measure.map_id]

theorem Good.prefix_state_map {n m : ℕ} (hG : Good q t μ n) (hm : m + 1 ≤ n) :
    (histLaw q t μ (m + 1)).map (fun h => (h.prefix, h.state)) = histLaw q t μ m ⊗ₘ tk t m := by
  obtain ⟨κ, hκm, hκ⟩ := hG.exists_kernel_succ hm
  haveI := hG.prob m (by omega)
  haveI := hG.t_markov m (by omega)
  rw [hG.eq_map_succ hm κ hκ, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun h : Hist X C (m + 1) => (h.prefix, h.state)) ∘ snocH = Prod.fst := by
    funext z; simp
  rw [this]
  exact Measure.fst_compProd _ _

theorem Good.prefix_map {n m : ℕ} (hG : Good q t μ n) (hm : m + 1 ≤ n) :
    (histLaw q t μ (m + 1)).map (fun h => h.prefix) = histLaw q t μ m := by
  haveI := hG.prob m (by omega)
  haveI := hG.t_markov m (by omega)
  have h1 : (fun h : Hist X C (m + 1) => h.prefix) =
      Prod.fst ∘ (fun h : Hist X C (m + 1) => (h.prefix, h.state)) := rfl
  rw [h1, ← Measure.map_map measurable_fst (by fun_prop), hG.prefix_state_map hm]
  exact Measure.fst_compProd _ _

theorem Good.state_zero_map {n : ℕ} (hG : Good q t μ n) :
    (histLaw q t μ 0).map (fun h => h.state) = q := by
  obtain ⟨κ, hκm, hκ⟩ := hG.exists_kernel_zero
  haveI := hG.q_prob
  rw [hG.eq_map_zero κ hκ, Measure.map_map (by fun_prop) (by fun_prop)]
  have : (fun h : Hist X C 0 => h.state) ∘ snoc0 = Prod.fst := by funext z; simp
  rw [this]
  exact Measure.fst_compProd _ _

/-- the control is drawn from `μ m (obs)` given the observation. -/
theorem Good.obs_control_map {n m : ℕ} (hG : Good q t μ n) (hm : m ≤ n)
    (κ : Kernel (Obs X C m) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ o ∂((histLaw q t μ m).map (fun h => h.obs)), κ o = μ m o) :
    (histLaw q t μ m).map (fun h => (h.obs, h.control)) =
      ((histLaw q t μ m).map (fun h => h.obs)) ⊗ₘ κ := by
  haveI := hG.q_prob
  cases m with
  | zero =>
    obtain ⟨κ0, hκ0m, hκ0⟩ := hG.exists_kernel_zero
    have hobs : (fun h : Hist X C 0 => h.obs) ∘ snoc0 = (fun z => Obs.init z.1) := by
      funext z; simp [obs_zero_eq]
    have hoc : (fun h : Hist X C 0 => (h.obs, h.control)) ∘ snoc0 =
        Prod.map (fun y => Obs.init y) id := by
      funext z; simp [obs_zero_eq, Prod.map]
    rw [hG.eq_map_zero κ0 hκ0, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), hoc, hobs]
    have : (fun z : X 0 × C => (Obs.init z.1 : Obs X C 0)) = (fun y => Obs.init y) ∘ Prod.fst :=
      rfl
    have hf : (q ⊗ₘ κ0).map Prod.fst = q := Measure.fst_compProd q κ0
    rw [this, ← Measure.map_map (by fun_prop) measurable_fst, hf]
    apply compProd_map_prodMap q measurable_obsInit κ0 κ
    rw [hG.eq_map_zero κ0 hκ0, Measure.map_map (by fun_prop) (by fun_prop), hobs, this,
      ← Measure.map_map (by fun_prop) measurable_fst, hf] at hκ
    have h2 := ae_comp_of_ae_map measurable_obsInit hκ
    filter_upwards [h2, hκ0] with y h1 h2
    rw [h1, h2]
  | succ m =>
    obtain ⟨κ1, hκ1m, hκ1⟩ := hG.exists_kernel_succ hm
    haveI := hG.prob m (by omega)
    haveI := hG.t_markov m (by omega)
    have hobs : (fun h : Hist X C (m + 1) => h.obs) ∘ snocH =
        (fun x : Hist X C m × X (m + 1) => x.1.extend x.2) ∘ Prod.fst := by
      funext z; simp
    have hoc : (fun h : Hist X C (m + 1) => (h.obs, h.control)) ∘ snocH =
        Prod.map (fun x : Hist X C m × X (m + 1) => x.1.extend x.2) id := by
      funext z; simp [Prod.map]
    have hf : ((histLaw q t μ m ⊗ₘ tk t m) ⊗ₘ κ1).map Prod.fst = histLaw q t μ m ⊗ₘ tk t m :=
      Measure.fst_compProd _ κ1
    rw [hG.eq_map_succ hm κ1 hκ1, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), hoc, hobs,
      ← Measure.map_map (by fun_prop) measurable_fst, hf]
    apply compProd_map_prodMap _ measurable_extend κ1 κ
    rw [hG.eq_map_succ hm κ1 hκ1, Measure.map_map (by fun_prop) (by fun_prop), hobs,
      ← Measure.map_map (by fun_prop) measurable_fst, hf] at hκ
    have h2 := ae_comp_of_ae_map measurable_extend hκ
    filter_upwards [h2, hκ1] with y h1 h2
    rw [h1, h2]

end BertsekasShreve.ImperfectInfo.HL

-- ===== HL4 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {X : ℕ → Type} {C : Type} [∀ j, MeasurableSpace (X j)] [MeasurableSpace C]
variable {q : Measure (X 0)} {t : (j : ℕ) → Kernel (X j × C) (X (j + 1))}
  {μ : (n : ℕ) → Obs X C n → Measure C}
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

/-- Null measurability of all evaluations, for every probability measure. -/
def UMKer {Y : Type} [MeasurableSpace Y] (m : Y → Measure C) : Prop :=
  ∀ ρ : Measure Y, IsProbabilityMeasure ρ → ∀ D : Set C, MeasurableSet D →
    NullMeasurable (fun y => m y D) ρ

theorem UMKer.exists_kernel {Y : Type} [MeasurableSpace Y] {m : Y → Measure C} (hm : UMKer m)
    (hmp : ∀ y, IsProbabilityMeasure (m y)) (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    ∃ κ : Kernel Y C, IsMarkovKernel κ ∧ ∀ᵐ y ∂ρ, κ y = m y :=
  exists_kernel_ae_eq ρ m hmp (fun D hD => hm ρ inferInstance D hD)

/-- Marginal of `(F(obs), control)` when the control kernel factors through the statistic `F`. -/
theorem Good.stat_control_map {n k : ℕ} (hG : Good q t μ n) (hk : k ≤ n) {Y : Type}
    [MeasurableSpace Y] {F : Obs X C k → Y} (hF : Measurable F) {m : Y → Measure C}
    (hfac : ∀ o, μ k o = m (F o))
    (κ : Kernel Y C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ y ∂((histLaw q t μ k).map (fun h => F h.obs)), κ y = m y) :
    (histLaw q t μ k).map (fun h => (F h.obs, h.control)) =
      ((histLaw q t μ k).map (fun h => F h.obs)) ⊗ₘ κ := by
  haveI := hG.prob k hk
  have hmo : (histLaw q t μ k).map (fun h => F h.obs) =
      ((histLaw q t μ k).map (fun h => h.obs)).map F := by
    rw [Measure.map_map hF (by fun_prop)]; rfl
  have h1 : ∀ᵐ o ∂((histLaw q t μ k).map (fun h => h.obs)), (κ.comap F hF) o = μ k o := by
    rw [hmo] at hκ
    filter_upwards [ae_comp_of_ae_map hF hκ] with o ho
    rw [Kernel.comap_apply, ho, hfac]
  have h2 := hG.obs_control_map hk (κ.comap F hF) h1
  have h3 : (fun h : Hist X C k => (F h.obs, h.control)) =
      Prod.map F id ∘ (fun h => (h.obs, h.control)) := rfl
  rw [h3, ← Measure.map_map (hF.prodMap measurable_id) (by fun_prop), h2, hmo]
  exact compProd_map_prodMap _ hF _ κ (Filter.Eventually.of_forall fun o => rfl)

/-- state-control marginal of a history law. -/
noncomputable def marg {k : ℕ} (P : Measure (Hist X C k)) : Measure (X k × C) :=
  P.map (fun h => (h.state, h.control))

/-- the law of the next state. -/
theorem Good.state_succ_map {n m : ℕ} (hG : Good q t μ n) (hm : m + 1 ≤ n) :
    (histLaw q t μ (m + 1)).map (fun h => h.state) = t m ∘ₘ marg (histLaw q t μ m) := by
  haveI := hG.prob m (by omega)
  haveI := hG.t_markov m (by omega)
  have h1 : (fun h : Hist X C (m + 1) => h.state) =
      Prod.snd ∘ (fun h : Hist X C (m + 1) => (h.prefix, h.state)) := rfl
  rw [h1, ← Measure.map_map measurable_snd (by fun_prop), hG.prefix_state_map hm]
  have : (histLaw q t μ m ⊗ₘ tk t m).map Prod.snd = tk t m ∘ₘ histLaw q t μ m :=
    Measure.snd_compProd _ _
  rw [this]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), marg, Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop)]
  rfl

end BertsekasShreve.ImperfectInfo.HL

-- ===== HL5 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem compProd_prodMkLeft_apply {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel β γ) [IsMarkovKernel η]
    (a : α) : (κ ⊗ₖ Kernel.prodMkLeft α η) a = (κ a) ⊗ₘ η := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Kernel.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  rfl

theorem compProd_prodMkLeft_comp {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsMarkovKernel κ] (η : Kernel β γ) [IsMarkovKernel η]
    (q : Measure α) [IsProbabilityMeasure q] :
    (κ ⊗ₖ Kernel.prodMkLeft α η) ∘ₘ q = (κ ∘ₘ q) ⊗ₘ η := by
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _), Measure.compProd_apply_prod hs ht]
  simp_rw [compProd_prodMkLeft_apply, Measure.compProd_apply_prod hs ht]
  rw [← lintegral_indicator hs, Measure.lintegral_bind (Kernel.aemeasurable _)
    ((Kernel.measurable_coe η ht).indicator hs).aemeasurable]
  congr 1; funext a
  rw [lintegral_indicator hs]

variable {X : ℕ → Type} {C : Type} [∀ j, MeasurableSpace (X j)] [MeasurableSpace C]
variable {q : Measure (X 0)} {t : (j : ℕ) → Kernel (X j × C) (X (j + 1))}
  {μ : (n : ℕ) → Obs X C n → Measure C}
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C] [MeasurableSingletonClass (X 0)]

theorem Good.withInit {n : ℕ} (hG : Good q t μ n) (q' : Measure (X 0)) [IsProbabilityMeasure q'] :
    Good q' t μ n := ⟨inferInstance, hG.t_markov, hG.μ_prob, hG.μ_um⟩

/-- The laws started at the point masses `δ_y` are glued by a measurable kernel, for `q`-a.e. `y`,
and their `q`-mixture is the law started at `q`. -/
theorem Good.exists_mix {n : ℕ} (hG : Good q t μ n) :
    ∀ m ≤ n, ∃ K : Kernel (X 0) (Hist X C m), IsMarkovKernel K ∧
      (∀ᵐ y ∂q, K y = histLaw (Measure.dirac y) t μ m) ∧ K ∘ₘ q = histLaw q t μ m
  | 0, _ => by
    haveI := hG.q_prob
    obtain ⟨κ0, hκ0m, hκ0⟩ := hG.exists_kernel_zero
    refine ⟨(Kernel.id ×ₖ κ0).map snoc0, Kernel.IsMarkovKernel.map _ (by fun_prop), ?_, ?_⟩
    · filter_upwards [hκ0] with y hy
      have hGy := hG.withInit (Measure.dirac y)
      have hae : ∀ᵐ y' ∂(Measure.dirac y), κ0 y' = μ 0 (Obs.init y') := by
        rw [MeasureTheory.ae_dirac_eq]; exact hy
      rw [hGy.eq_map_zero κ0 hae, Kernel.map_apply _ (by fun_prop)]
      congr 1
      rw [Measure.compProd_eq_comp_prod, Measure.dirac_bind (Kernel.measurable _)]
    · rw [hG.eq_map_zero κ0 hκ0, Measure.compProd_eq_comp_prod, ← Measure.map_comp _ _ (by fun_prop)]
  | m + 1, hm => by
    haveI := hG.q_prob
    obtain ⟨K, hKm, hKae, hKq⟩ := hG.exists_mix m (by omega)
    obtain ⟨κ1, hκ1m, hκ1⟩ := hG.exists_kernel_succ hm
    haveI := hG.t_markov m (by omega)
    let W : Kernel (X 0) (Hist X C m × X (m + 1)) := K ⊗ₖ Kernel.prodMkLeft (X 0) (tk t m)
    let V : Kernel (X 0) ((Hist X C m × X (m + 1)) × C) := W ⊗ₖ Kernel.prodMkLeft (X 0) κ1
    have hWq : W ∘ₘ q = histLaw q t μ m ⊗ₘ tk t m := by
      rw [compProd_prodMkLeft_comp, hKq]
    have hVq : V ∘ₘ q = (histLaw q t μ m ⊗ₘ tk t m) ⊗ₘ κ1 := by
      rw [compProd_prodMkLeft_comp, hWq]
    refine ⟨V.map snocH, Kernel.IsMarkovKernel.map _ (by fun_prop), ?_, ?_⟩
    · rw [← hWq] at hκ1
      have h2 := Measure.ae_ae_of_ae_comp hκ1
      filter_upwards [hKae, h2] with y hy hy2
      have hGy := hG.withInit (Measure.dirac y)
      have hWy : W y = histLaw (Measure.dirac y) t μ m ⊗ₘ tk t m := by
        simp only [W]; rw [compProd_prodMkLeft_apply, hy]
      rw [hWy] at hy2
      rw [hGy.eq_map_succ hm κ1 hy2, Kernel.map_apply _ (by fun_prop)]
      congr 1
      simp only [V]; rw [compProd_prodMkLeft_apply, hWy]
    · rw [← Measure.map_comp _ _ (by fun_prop), hVq, hG.eq_map_succ hm κ1 hκ1]

end BertsekasShreve.ImperfectInfo.HL

-- ===== StdBorel =====

open MeasureTheory Set

namespace BertsekasShreve.ImperfectInfo.HL

/-- A Borel space in the sense of Definition 7.7 is standard Borel. -/
theorem standardBorel_of_isBorelSpace {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (hX : IsBorelSpace X) : StandardBorelSpace X := by
  obtain ⟨Y, τY, hYp, e, he, hrange⟩ := hX
  letI : MeasurableSpace Y := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  haveI : StandardBorelSpace Y := inferInstance
  haveI hR : StandardBorelSpace (range e) := MeasurableSet.standardBorel hrange
  let f : X ≃ₜ range e := he.toHomeomorph
  let g : X ≃ᵐ range e := f.toMeasurableEquiv
  obtain ⟨τ, hτB, hτP⟩ := hR.polish
  let τX : TopologicalSpace X := τ.induced g
  refine ⟨⟨τX, ?_, ?_⟩⟩
  · constructor
    -- borel τX = comap g (borel τ) = comap g (subtype σ-algebra) = σ-algebra of X
    have h1 : @borel X τX = MeasurableSpace.comap g (@borel _ τ) := by
      rw [@borel_comap]
    rw [h1, ← hτB.measurable_eq]
    exact g.measurableEmbedding.comap_eq.symm
  · exact @Equiv.polishSpace_induced X (range e) τ hτP g.toEquiv

end BertsekasShreve.ImperfectInfo.HL

-- ===== ISI1 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Abstract uniqueness of the marginal recursion -/

theorem marg_unique {Y : ℕ → Type} [∀ k, MeasurableSpace (Y k)] {C : Type} [MeasurableSpace C]
    [MeasurableSpace.CountablyGenerated C] [Nonempty C]
    (T : (k : ℕ) → Kernel (Y k × C) (Y (k + 1))) (m : (k : ℕ) → Y k → Measure C)
    (hm : ∀ k, UMKer (m k)) (hmp : ∀ k y, IsProbabilityMeasure (m k y))
    (L L' : (k : ℕ) → Measure (Y k × C)) (n : ℕ)
    (hprob : ∀ k ≤ n, IsProbabilityMeasure (L k))
    (h0 : (L 0).fst = (L' 0).fst)
    (hfst : ∀ k, k + 1 ≤ n → (L (k + 1)).fst = T k ∘ₘ L k)
    (hfst' : ∀ k, k + 1 ≤ n → (L' (k + 1)).fst = T k ∘ₘ L' k)
    (hfac : ∀ k ≤ n, ∀ κ : Kernel (Y k) C, IsMarkovKernel κ → (∀ᵐ y ∂(L k).fst, κ y = m k y) →
      L k = (L k).fst ⊗ₘ κ)
    (hfac' : ∀ k ≤ n, ∀ κ : Kernel (Y k) C, IsMarkovKernel κ → (∀ᵐ y ∂(L' k).fst, κ y = m k y) →
      L' k = (L' k).fst ⊗ₘ κ) :
    ∀ k ≤ n, L k = L' k := by
  have step : ∀ k ≤ n, (L k).fst = (L' k).fst → L k = L' k := by
    intro k hk hf
    haveI := hprob k hk
    haveI : IsProbabilityMeasure (L k).fst := inferInstance
    obtain ⟨κ, hκm, hκ⟩ := (hm k).exists_kernel (hmp k) (L k).fst
    rw [hfac k hk κ hκm hκ, hfac' k hk κ hκm (hf ▸ hκ), hf]
  intro k hk
  induction k with
  | zero => exact step 0 hk h0
  | succ k ih =>
    refine step (k + 1) hk ?_
    rw [hfst k hk, hfst' k hk, ih (by omega)]

end BertsekasShreve.ImperfectInfo.HL

namespace BertsekasShreve.ImperfectInfo

open HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem measurable_infoOf {k : ℕ} :
    Measurable (fun o : Obs (fun _ => S × Z) C k => ISIModel.infoOf o) :=
  (measurable_pi_lambda _ fun m => measurable_snd.comp ((measurable_pi_apply m).comp measurable_fst)).prodMk
    measurable_snd

theorem measurable_probCoe_apply {D : Set C} (hD : MeasurableSet D) :
    Measurable (fun P : ProbabilityMeasure C => (P : Measure C) D) :=
  (Measure.measurable_coe hD).comp measurable_subtype_coe

/-- universal measurability of a composite. -/
theorem nullMeasurable_comp_univ {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ProbabilityMeasure C} (hf : UnivMeasurable f) {g : α → β} (hg : Measurable g)
    (ρ : Measure α) [IsProbabilityMeasure ρ] {D : Set C} (hD : MeasurableSet D) :
    NullMeasurable (fun a => (f (g a) : Measure C) D) ρ := by
  have : IsProbabilityMeasure (ρ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have h1 : NullMeasurable (f ∘ g) ρ :=
    (hf (ρ.map g) this).comp_quasiMeasurePreserving ⟨hg, Measure.AbsolutelyContinuous.rfl⟩
  exact (measurable_probCoe_apply hD).comp_nullMeasurable h1

theorem umKer_of_univ {Y : Type} [MeasurableSpace Y] {f : Y → ProbabilityMeasure C}
    (hf : UnivMeasurable f) : UMKer (fun y => (f y : Measure C)) :=
  fun ρ hρ D hD => nullMeasurable_comp_univ hf measurable_id ρ hD

namespace ISIModel

variable (M : ISIModel S C Z)

theorem cg (M : ISIModel S C Z) : MeasurableSpace.CountablyGenerated C := by
  haveI := standardBorel_of_isBorelSpace M.borel_C; infer_instance

theorem nonemptyC (M : ISIModel S C Z) : Nonempty C := M.nonempty_C

instance stepKernel_markov : IsMarkovKernel M.stepKernel := by
  haveI := M.t_markov; haveI := M.s_markov
  unfold stepKernel; infer_instance

theorem good (π : (k : ℕ) → ProbabilityMeasure S × Info Z C k → ProbabilityMeasure C)
    (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (n : ℕ) :
    Good ((p : Measure S) ⊗ₘ M.s0) (fun _ => M.stepKernel)
      (fun n o => (π n (p, infoOf o) : Measure C)) n := by
  haveI := M.s0_markov
  refine ⟨inferInstance, fun j _ => M.stepKernel_markov, fun m o => inferInstance, ?_⟩
  intro m ρ hρ D hD
  exact nullMeasurable_comp_univ (hπ.1 m) (measurable_const.prodMk measurable_infoOf) ρ hD

end ISIModel

namespace SuffStat

variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)

theorem measurable_stat (p : ProbabilityMeasure S) (k : ℕ) :
    Measurable (fun o : Obs (fun _ => S × Z) C k => σ.η k (p, ISIModel.infoOf o)) :=
  (σ.η_measurable k).comp (measurable_const.prodMk measurable_infoOf)

theorem msc0 (σ : SuffStat M Y) : MeasurableSingletonClass (Y 0) := by
  haveI := σ.borel_Y 0
  haveI := standardBorel_of_isBorelSpace (σ.isBorel_Y 0); infer_instance

theorem psi_good (μ : (n : ℕ) → Obs Y C n → ProbabilityMeasure C) (hμ : σ.IsPolicy μ)
    (q : Measure (Y 0)) [IsProbabilityMeasure q] :
    Good q σ.that (fun n o => (μ n o : Measure C)) (M.N - 1) := by
  refine ⟨inferInstance, fun j hj => σ.that_markov j (by omega), fun m o => inferInstance, ?_⟩
  intro m ρ hρ D hD
  exact nullMeasurable_comp_univ (hμ.1 m) measurable_id ρ hD

/-- the (ISI) marginal law of `(η_k, u_k)`. -/
noncomputable def isiMarg (π : (k : ℕ) → ProbabilityMeasure S × Info Z C k → ProbabilityMeasure C)
    (p : ProbabilityMeasure S) (k : ℕ) : Measure (Y k × C) :=
  (M.law π p k).map (fun h => (σ.η k (p, ISIModel.infoOf h.obs), h.control))

/-- the (PSI) marginal law of `(y_k, u_k)`. -/
noncomputable def psiMarg (μ : (n : ℕ) → Obs Y C n → ProbabilityMeasure C) (q : Measure (Y 0))
    (k : ℕ) : Measure (Y k × C) :=
  marg (σ.lawHat μ q k)

variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem isiMarg_prob (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (k : ℕ) :
    IsProbabilityMeasure (σ.isiMarg π p k) := by
  have : IsProbabilityMeasure (M.law π p k) := (M.good π hπ p k).prob k le_rfl
  exact Measure.isProbabilityMeasure_map
    ((σ.measurable_stat p k).comp measurable_obs |>.prodMk measurable_control).aemeasurable

theorem isiMarg_zero_fst (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) :
    (σ.isiMarg π p 0).fst = σ.phi p := by
  have hG := M.good π hπ p 0
  unfold isiMarg Measure.fst
  have hmeas : Measurable (fun h : Hist (fun _ => S × Z) C 0 =>
      (σ.η 0 (p, ISIModel.infoOf h.obs), h.control)) :=
    ((σ.measurable_stat p 0).comp measurable_obs).prodMk measurable_control
  rw [Measure.map_map measurable_fst hmeas]
  have : (Prod.fst ∘ fun h : Hist (fun _ => S × Z) C 0 =>
      (σ.η 0 (p, ISIModel.infoOf h.obs), h.control)) =
      (fun xz : S × Z => σ.η 0 (p, ((fun _ => xz.2), fun i => Fin.elim0 i))) ∘
        (fun h : Hist (fun _ => S × Z) C 0 => h.state) := by
    funext h
    simp only [Function.comp, obs_zero_eq, ISIModel.infoOf, Obs.init]
    congr 3
  have hm2 : Measurable (fun xz : S × Z => σ.η 0 (p, ((fun _ => xz.2), fun i => Fin.elim0 i))) :=
    (σ.η_measurable 0).comp (measurable_const.prodMk
      ((measurable_pi_lambda _ fun _ => measurable_snd).prodMk measurable_const))
  rw [this, ← Measure.map_map hm2 (by fun_prop)]
  unfold ISIModel.law
  rw [hG.state_zero_map]
  rfl


theorem measurable_G0 (p : ProbabilityMeasure S) (k : ℕ) :
    Measurable (fun h : Hist (fun _ => S × Z) C k =>
      (σ.η k (p, ISIModel.infoOf h.obs), h.control)) :=
  ((σ.measurable_stat p k).comp measurable_obs).prodMk measurable_control

theorem isiMarg_succ_fst (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (k : ℕ)
    (hk : k + 1 < M.N) :
    (σ.isiMarg π p (k + 1)).fst = σ.that k ∘ₘ σ.isiMarg π p k := by
  have hG := M.good π hπ p (k + 1)
  haveI := σ.that_markov k hk
  have hP1 : IsProbabilityMeasure (M.law π p (k + 1)) := hG.prob (k + 1) le_rfl
  haveI := σ.isiMarg_prob π hπ p k
  have hGm := σ.measurable_G0 p k
  have hG1 : Measurable (fun h : Hist (fun _ => S × Z) C (k + 1) =>
      σ.η (k + 1) (p, ISIModel.infoOf h.obs)) := (σ.measurable_stat p (k + 1)).comp measurable_obs
  have hJm : Measurable (fun h : Hist (fun _ => S × Z) C (k + 1) =>
      ((σ.η k (p, ISIModel.infoOf h.prefix.obs), h.prefix.control),
        σ.η (k + 1) (p, ISIModel.infoOf h.obs))) := (hGm.comp measurable_prefix).prodMk hG1
  have hJ : (M.law π p (k + 1)).map (fun h =>
      ((σ.η k (p, ISIModel.infoOf h.prefix.obs), h.prefix.control),
        σ.η (k + 1) (p, ISIModel.infoOf h.obs))) = σ.isiMarg π p k ⊗ₘ σ.that k := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply hJm (hA.prod hB)]
    have hset : (fun h : Hist (fun _ => S × Z) C (k + 1) =>
        ((σ.η k (p, ISIModel.infoOf h.prefix.obs), h.prefix.control),
          σ.η (k + 1) (p, ISIModel.infoOf h.obs))) ⁻¹' (A ×ˢ B) =
        {h | (σ.η k (p, ISIModel.infoOf h.prefix.obs), h.prefix.control) ∈ A ∧
          σ.η (k + 1) (p, ISIModel.infoOf h.obs) ∈ B} := by ext; simp
    rw [hset, σ.cond_trans k hk π hπ p A B hA hB, Measure.compProd_apply_prod hA hB]
    have hf : Measurable (A.indicator (fun yu => σ.that k yu B)) :=
      (Kernel.measurable_coe _ hB).indicator hA
    have step1 : (∫⁻ h, A.indicator (fun yu => σ.that k yu B)
        (σ.η k (p, ISIModel.infoOf h.prefix.obs), h.prefix.control) ∂(M.law π p (k + 1))) =
        ∫⁻ x, A.indicator (fun yu => σ.that k yu B) x ∂(σ.isiMarg π p k) := by
      unfold isiMarg ISIModel.law
      rw [lintegral_map hf hGm, ← hG.prefix_map le_rfl]
      exact (lintegral_map (hf.comp hGm) measurable_prefix).symm
    rw [step1, lintegral_indicator hA]
  have e3 : (fun h : Hist (fun _ => S × Z) C (k + 1) => σ.η (k + 1) (p, ISIModel.infoOf h.obs)) =
      Prod.snd ∘ (fun h : Hist (fun _ => S × Z) C (k + 1) =>
      ((σ.η k (p, ISIModel.infoOf h.prefix.obs), h.prefix.control),
        σ.η (k + 1) (p, ISIModel.infoOf h.obs))) := rfl
  unfold isiMarg Measure.fst
  rw [Measure.map_map measurable_fst (σ.measurable_G0 p (k + 1))]
  have e4 : Prod.fst ∘ (fun h : Hist (fun _ => S × Z) C (k + 1) =>
      (σ.η (k + 1) (p, ISIModel.infoOf h.obs), h.control)) =
      (fun h => σ.η (k + 1) (p, ISIModel.infoOf h.obs)) := rfl
  rw [e4, e3, ← Measure.map_map measurable_snd hJm, hJ]
  exact Measure.snd_compProd _ _

theorem toISI_univ (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ) (k : ℕ) :
    UnivMeasurable (σ.toISI μ k) := by
  intro ν hν
  have : IsProbabilityMeasure (ν.map (σ.η k)) :=
    Measure.isProbabilityMeasure_map (σ.η_measurable k).aemeasurable
  exact (hμ.1 k (ν.map (σ.η k)) this).comp_quasiMeasurePreserving
    ⟨σ.η_measurable k, Measure.AbsolutelyContinuous.rfl⟩

theorem U_eq_Uhat (k : ℕ) (hk : k < M.N) (p : ProbabilityMeasure S) (i : Info Z C k) :
    M.U k i = σ.Uhat k (σ.η k (p, i)) := by
  ext u
  have := congrArg (fun T : Set (Info Z C k × C) => (i, u) ∈ T) (σ.Gamma_eq k hk p)
  simpa [GammaSet, Uhat] using this

theorem toISI_isPolicy (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ) :
    M.IsPolicy (σ.toISI μ) := by
  refine ⟨σ.toISI_univ μ hμ, fun k hk p i => ?_⟩
  simp only [toISI]
  rw [σ.U_eq_Uhat k hk p i]
  exact hμ.2 k hk _

theorem markov_isPolicy (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ) :
    σ.IsPolicy (markovToPolicy μ) := by
  refine ⟨fun n => ?_, fun n hn o => hμ.2 n hn _⟩
  intro ν hν
  have hm : Measurable (fun o : Obs Y C n => o.1 (Fin.last n)) :=
    (measurable_pi_apply _).comp measurable_fst
  have : IsProbabilityMeasure (ν.map (fun o : Obs Y C n => o.1 (Fin.last n))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  exact (hμ.1 n _ this).comp_quasiMeasurePreserving ⟨hm, Measure.AbsolutelyContinuous.rfl⟩

theorem isiMarg_markov (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ)
    (p : ProbabilityMeasure S) (k : ℕ) (κ : Kernel (Y k) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ y ∂(σ.isiMarg (σ.toISI μ) p k).fst, κ y = μ k y) :
    σ.isiMarg (σ.toISI μ) p k = (σ.isiMarg (σ.toISI μ) p k).fst ⊗ₘ κ := by
  have hG := M.good (σ.toISI μ) (σ.toISI_isPolicy μ hμ) p k
  have hfst : (σ.isiMarg (σ.toISI μ) p k).fst =
      (M.law (σ.toISI μ) p k).map (fun h => σ.η k (p, ISIModel.infoOf h.obs)) := by
    unfold isiMarg Measure.fst
    rw [Measure.map_map measurable_fst (σ.measurable_G0 p k)]; rfl
  rw [hfst] at hκ ⊢
  exact hG.stat_control_map le_rfl (σ.measurable_stat p k) (m := fun y => (μ k y : Measure C))
    (fun o => rfl) κ hκ

instance phi_prob (p : ProbabilityMeasure S) : IsProbabilityMeasure (σ.phi p) := by
  haveI := M.s0_markov
  unfold phi
  exact Measure.isProbabilityMeasure_map
    ((σ.η_measurable 0).comp (measurable_const.prodMk
      ((measurable_pi_lambda _ fun _ => measurable_snd).prodMk measurable_const))).aemeasurable

variable [MeasurableSingletonClass (Y 0)]

theorem psiMarg_prob (μ) (hμ : σ.IsPolicy μ) (q : Measure (Y 0)) [IsProbabilityMeasure q] (k : ℕ)
    (hk : k ≤ M.N - 1) : IsProbabilityMeasure (σ.psiMarg μ q k) := by
  have : IsProbabilityMeasure (σ.lawHat μ q k) := (σ.psi_good μ hμ q).prob k hk
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem psiMarg_zero_fst (μ) (hμ : σ.IsPolicy μ) (q : Measure (Y 0)) [IsProbabilityMeasure q] :
    (σ.psiMarg μ q 0).fst = q := by
  unfold psiMarg marg Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact (σ.psi_good μ hμ q).state_zero_map

theorem psiMarg_succ_fst (μ) (hμ : σ.IsPolicy μ) (q : Measure (Y 0)) [IsProbabilityMeasure q]
    (k : ℕ) (hk : k + 1 ≤ M.N - 1) :
    (σ.psiMarg μ q (k + 1)).fst = σ.that k ∘ₘ σ.psiMarg μ q k := by
  unfold psiMarg Measure.fst
  conv_lhs => unfold marg
  rw [Measure.map_map measurable_fst (by fun_prop)]
  exact (σ.psi_good μ hμ q).state_succ_map hk

theorem psiMarg_markov (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ)
    (q : Measure (Y 0)) [IsProbabilityMeasure q] (k : ℕ) (hk : k ≤ M.N - 1)
    (κ : Kernel (Y k) C) [IsMarkovKernel κ]
    (hκ : ∀ᵐ y ∂(σ.psiMarg (markovToPolicy μ) q k).fst, κ y = μ k y) :
    σ.psiMarg (markovToPolicy μ) q k = (σ.psiMarg (markovToPolicy μ) q k).fst ⊗ₘ κ := by
  have hG := σ.psi_good (markovToPolicy μ) (σ.markov_isPolicy μ hμ) q
  have hF : Measurable (fun o : Obs Y C k => o.1 (Fin.last k)) :=
    (measurable_pi_apply _).comp measurable_fst
  have hfst : (σ.psiMarg (markovToPolicy μ) q k).fst =
      (σ.lawHat (markovToPolicy μ) q k).map (fun h => (h.obs).1 (Fin.last k)) := by
    unfold psiMarg marg Measure.fst
    rw [Measure.map_map measurable_fst (by fun_prop)]; rfl
  rw [hfst] at hκ ⊢
  exact hG.stat_control_map hk hF (m := fun y => (μ k y : Measure C)) (fun o => rfl) κ hκ

/-- Under a Markov (PSI) policy, the (ISI) marginals of `(η_k, u_k)` are the (PSI) marginals
started at `φ(p)`. -/
theorem isiMarg_eq_psiMarg (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ)
    (p : ProbabilityMeasure S) :
    ∀ k ≤ M.N - 1, σ.isiMarg (σ.toISI μ) p k = σ.psiMarg (markovToPolicy μ) (σ.phi p) k := by
  have hπ := σ.toISI_isPolicy μ hμ
  have hμ' := σ.markov_isPolicy μ hμ
  refine marg_unique σ.that (fun k y => (μ k y : Measure C)) (fun k => umKer_of_univ (hμ.1 k))
    (fun k y => inferInstance) _ _ (M.N - 1) (fun k _ => σ.isiMarg_prob _ hπ p k) ?_ ?_ ?_ ?_ ?_
  · rw [σ.isiMarg_zero_fst _ hπ, σ.psiMarg_zero_fst _ hμ']
  · intro k hk; exact σ.isiMarg_succ_fst _ hπ p k (by omega)
  · intro k hk; exact σ.psiMarg_succ_fst _ hμ' _ k hk
  · intro k hk κ hκm hκ; exact σ.isiMarg_markov μ hμ p k κ hκ
  · intro k hk κ hκm hκ; exact σ.psiMarg_markov μ hμ _ k hk κ hκ

end SuffStat

end BertsekasShreve.ImperfectInfo

-- ===== LIN =====

open MeasureTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open BertsekasShreve.BorelFinite (bsum)
open BertsekasShreve.FiniteHorizon (badd)

/-- the book's difference `a − b` of two integrals, with `∞ − ∞ = ∞`. -/
noncomputable def E (a b : ℝ≥0∞) : EReal := if a = ⊤ then ⊤ else (a : EReal) - (b : EReal)

theorem extIntegral_eq_E {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → EReal) :
    extIntegral μ f = E (∫⁻ x, posPart (f x) ∂μ) (∫⁻ x, negPart (f x) ∂μ) := rfl

theorem E_pos_neg (x : EReal) : E (posPart x) (negPart x) = x := by
  induction x using EReal.rec with
  | bot => simp [E, posPart, negPart]
  | top => simp [E, posPart, negPart]
  | coe r =>
    simp only [E, posPart, negPart, ← EReal.coe_neg, EReal.real_coe_toENNReal, ENNReal.ofReal_ne_top,
      if_false]
    rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal]
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (by linarith : -r ≤ 0)]; simp
    · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -r), ← EReal.coe_sub]; simp

theorem bsum_cons (x : EReal) (l : List EReal) : bsum (x :: l) = badd x (bsum l) := rfl

theorem sum_ne_top {n : ℕ} (f : Fin n → EReal) (h : ∀ k, f k ≠ ⊤) : ∑ k, f k ≠ ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact EReal.add_ne_top (h 0) (ih _ fun k => h k.succ)

theorem bsum_ofFn {n : ℕ} (f : Fin n → EReal) :
    bsum (List.ofFn f) = if ∃ k, f k = ⊤ then ⊤ else ∑ k, f k := by
  induction n with
  | zero => simp [bsum]
  | succ n ih =>
    rw [List.ofFn_succ, bsum_cons, ih, Fin.sum_univ_succ, badd]
    by_cases h0 : f 0 = ⊤
    · have : ∃ k, f k = ⊤ := ⟨0, h0⟩
      simp [h0, this]
    · by_cases h1 : ∃ k : Fin n, f k.succ = ⊤
      · have : ∃ k, f k = ⊤ := ⟨_, h1.choose_spec⟩
        simp [h1, this]
      · have : ¬ ∃ k, f k = ⊤ := by
          rintro ⟨k, hk⟩
          refine Fin.cases (fun h => h0 h) (fun j h => h1 ⟨j, h⟩) k hk
        have hs : ∑ k : Fin n, f k.succ ≠ ⊤ := sum_ne_top _ (fun k hk => h1 ⟨k, hk⟩)
        simp [h0, h1, this, hs]

theorem sum_eq_bot {n : ℕ} (f : Fin n → EReal) (h : ∀ k, f k ≠ ⊤) (hb : ∃ j, f j = ⊥) :
    ∑ k, f k = ⊥ := by
  obtain ⟨j, hj⟩ := hb
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj, EReal.bot_add]

theorem sum_coe {n : ℕ} (r : Fin n → ℝ) : ∑ k, ((r k : ℝ) : EReal) = ((∑ k, r k : ℝ) : EReal) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ih, EReal.coe_add]

variable {n : ℕ} (c : Fin n → ℝ) (a b : Fin n → ℝ≥0∞)

/-- pointwise bookkeeping for `F = bsum_k c_k (a_k ⊖ b_k)`. -/
theorem pw (hc : ∀ k, 0 < c k) :
    posPart (bsum (List.ofFn fun k => (c k : EReal) * E (a k) (b k))) +
        ∑ k, ENNReal.ofReal (c k) * b k =
      negPart (bsum (List.ofFn fun k => (c k : EReal) * E (a k) (b k))) +
        ∑ k, ENNReal.ofReal (c k) * a k ∧
    negPart (bsum (List.ofFn fun k => (c k : EReal) * E (a k) (b k))) ≤
        ∑ k, ENNReal.ofReal (c k) * b k ∧
    posPart (bsum (List.ofFn fun k => (c k : EReal) * E (a k) (b k))) ≤
        ∑ k, ENNReal.ofReal (c k) * a k := by
  rw [bsum_ofFn]
  have hcE : ∀ k, (c k : EReal) * E (a k) (b k) = ⊤ ↔ a k = ⊤ := by
    intro k
    constructor
    · intro h
      by_contra ha
      simp only [E, ha, if_false] at h
      by_cases hb : b k = ⊤
      · rw [hb, EReal.coe_ennreal_top, EReal.sub_top, EReal.coe_mul_bot_of_pos (hc k)] at h
        exact bot_ne_top h
      · rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, EReal.coe_ennreal_ofReal,
          EReal.coe_ennreal_ofReal, ← EReal.coe_sub, ← EReal.coe_mul] at h
        exact EReal.coe_ne_top _ h
    · intro ha; simp [E, ha, EReal.coe_mul_top_of_pos (hc k)]
  by_cases hA : ∃ k, a k = ⊤
  · obtain ⟨j, hj⟩ := hA
    have hsA : ∑ k, ENNReal.ofReal (c k) * a k = ⊤ := by
      rw [ENNReal.sum_eq_top]
      exact ⟨j, Finset.mem_univ _, by rw [hj, ENNReal.mul_top (by simpa using hc j)]⟩
    have : ∃ k, (c k : EReal) * E (a k) (b k) = ⊤ := ⟨j, (hcE j).2 hj⟩
    simp only [this, if_true, hsA, posPart, negPart, EReal.toENNReal_top, EReal.neg_top,
      EReal.toENNReal_bot, top_add, add_top, zero_le, le_top, and_self]
  · push_neg at hA
    have hnt : ¬ ∃ k, (c k : EReal) * E (a k) (b k) = ⊤ := by
      rintro ⟨k, hk⟩; exact hA k ((hcE k).1 hk)
    simp only [hnt, if_false]
    by_cases hB : ∃ k, b k = ⊤
    · obtain ⟨j, hj⟩ := hB
      have hsB : ∑ k, ENNReal.ofReal (c k) * b k = ⊤ := by
        rw [ENNReal.sum_eq_top]
        exact ⟨j, Finset.mem_univ _, by rw [hj, ENNReal.mul_top (by simpa using hc j)]⟩
      have hbot : ∑ k, (c k : EReal) * E (a k) (b k) = ⊥ := by
        refine sum_eq_bot _ (fun k hk => hnt ⟨k, hk⟩) ⟨j, ?_⟩
        simp only [E, hA j, if_false, hj, EReal.coe_ennreal_top, EReal.sub_top]
        exact EReal.coe_mul_bot_of_pos (hc j)
      simp only [hbot, hsB, posPart, negPart, EReal.toENNReal_bot, EReal.neg_bot,
        EReal.toENNReal_top, zero_add, top_add, le_top, zero_le, and_self]
    · push_neg at hB
      set α := fun k => (a k).toReal
      set β := fun k => (b k).toReal
      have ha : ∀ k, a k = ENNReal.ofReal (α k) := fun k => (ENNReal.ofReal_toReal (hA k)).symm
      have hb : ∀ k, b k = ENNReal.ofReal (β k) := fun k => (ENNReal.ofReal_toReal (hB k)).symm
      have hx : ∀ k, (c k : EReal) * E (a k) (b k) = ((c k * (α k - β k) : ℝ) : EReal) := by
        intro k
        simp only [E, hA k, if_false]
        rw [ha k, hb k, EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
          max_eq_left ENNReal.toReal_nonneg, max_eq_left ENNReal.toReal_nonneg]
        simp only [α, β, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
        rw [← EReal.coe_sub, ← EReal.coe_mul]
      simp_rw [hx]
      rw [sum_coe]
      set r := ∑ k, c k * (α k - β k)
      have hsa : ∑ k, ENNReal.ofReal (c k) * a k = ENNReal.ofReal (∑ k, c k * α k) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc k).le ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ha k, ← ENNReal.ofReal_mul (hc k).le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      have hsb : ∑ k, ENNReal.ofReal (c k) * b k = ENNReal.ofReal (∑ k, c k * β k) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (hc k).le ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb k, ← ENNReal.ofReal_mul (hc k).le, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      have hr : r = ∑ k, c k * α k - ∑ k, c k * β k := by
        simp only [r, mul_sub, Finset.sum_sub_distrib]
      have hα0 : 0 ≤ ∑ k, c k * α k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k).le ENNReal.toReal_nonneg
      have hβ0 : 0 ≤ ∑ k, c k * β k :=
        Finset.sum_nonneg fun k _ => mul_nonneg (hc k).le ENNReal.toReal_nonneg
      rw [hsa, hsb]
      simp only [posPart, negPart, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      refine ⟨?_, ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩
      rcases le_total 0 r with h | h
      · rw [ENNReal.ofReal_of_nonpos (by linarith : -r ≤ 0), zero_add,
          ← ENNReal.ofReal_add h hβ0]
        congr 1; linarith
      · rw [ENNReal.ofReal_of_nonpos h, zero_add, ← ENNReal.ofReal_add (by linarith) hα0]
        congr 1; linarith

theorem E_eq_of {x y u v SA SB : ℝ≥0∞} (h1 : x + SB = y + SA) (h2 : u + SB = v + SA)
    (hb1 : y ≤ SB) (hb2 : v ≤ SB) (ha1 : x ≤ SA) (ha2 : u ≤ SA) (hfin : SB ≠ ⊤ ∨ SA ≠ ⊤) :
    E x y = E u v := by
  have real_case : x ≠ ⊤ → y ≠ ⊤ → u ≠ ⊤ → v ≠ ⊤ → SA ≠ ⊤ → SB ≠ ⊤ → E x y = E u v := by
    intro hx hy hu hv hA hB
    simp only [E, hx, hu, if_false]
    rw [← EReal.coe_ennreal_toReal hx, ← EReal.coe_ennreal_toReal hy,
      ← EReal.coe_ennreal_toReal hu, ← EReal.coe_ennreal_toReal hv, ← EReal.coe_sub,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    have e1 := congrArg ENNReal.toReal h1
    have e2 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_add hx hB, ENNReal.toReal_add hy hA] at e1
    rw [ENNReal.toReal_add hu hB, ENNReal.toReal_add hv hA] at e2
    linarith
  rcases hfin with hB | hA
  · have hy : y ≠ ⊤ := ne_top_of_le_ne_top hB hb1
    have hv : v ≠ ⊤ := ne_top_of_le_ne_top hB hb2
    by_cases hA : SA = ⊤
    · have hx : x = ⊤ := by
        by_contra hx
        rw [hA, add_top] at h1
        exact ENNReal.add_ne_top.2 ⟨hx, hB⟩ h1
      have hu : u = ⊤ := by
        by_contra hu
        rw [hA, add_top] at h2
        exact ENNReal.add_ne_top.2 ⟨hu, hB⟩ h2
      simp [E, hx, hu]
    · exact real_case (ne_top_of_le_ne_top hA ha1) hy (ne_top_of_le_ne_top hA ha2) hv hA hB
  · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hA ha1
    have hu : u ≠ ⊤ := ne_top_of_le_ne_top hA ha2
    by_cases hB : SB = ⊤
    · have hy : y = ⊤ := by
        by_contra hy
        rw [hB, add_top] at h1
        exact ENNReal.add_ne_top.2 ⟨hy, hA⟩ h1.symm
      have hv : v = ⊤ := by
        by_contra hv
        rw [hB, add_top] at h2
        exact ENNReal.add_ne_top.2 ⟨hv, hA⟩ h2.symm
      simp [E, hx, hu, hy, hv, EReal.sub_top]
    · exact real_case hx (ne_top_of_le_ne_top hB hb1) hu (ne_top_of_le_ne_top hB hb2) hA hB

theorem lintegral_wsum {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (c : Fin n → ℝ)
    (a : Fin n → Ω → ℝ≥0∞) (ha : ∀ k, AEMeasurable (a k) P) :
    ∫⁻ ω, ∑ k, ENNReal.ofReal (c k) * a k ω ∂P = ∑ k, ENNReal.ofReal (c k) * ∫⁻ ω, a k ω ∂P := by
  rw [lintegral_finset_sum' _ (fun k _ => (ha k).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact lintegral_const_mul'' _ (ha k)

/-- The extended integral of `∑_k c_k (a_k ⊖ b_k)` (book conventions) is `∑_k c_k (∫a_k ⊖ ∫b_k)`
when all `∫ b_k` or all `∫ a_k` are finite. -/
theorem extIntegral_bsum {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ k, 0 < c k) (a b : Fin n → Ω → ℝ≥0∞) (ha : ∀ k, AEMeasurable (a k) P)
    (hb : ∀ k, AEMeasurable (b k) P)
    (hfin : (∀ k, ∫⁻ ω, b k ω ∂P ≠ ⊤) ∨ (∀ k, ∫⁻ ω, a k ω ∂P ≠ ⊤)) :
    extIntegral P (fun ω => bsum (List.ofFn fun k => (c k : EReal) * E (a k ω) (b k ω))) =
      bsum (List.ofFn fun k => (c k : EReal) * E (∫⁻ ω, a k ω ∂P) (∫⁻ ω, b k ω ∂P)) := by
  set G := bsum (List.ofFn fun k => (c k : EReal) * E (∫⁻ ω, a k ω ∂P) (∫⁻ ω, b k ω ∂P))
  have hG := pw c (fun k => ∫⁻ ω, a k ω ∂P) (fun k => ∫⁻ ω, b k ω ∂P) hc
  rw [extIntegral_eq_E, ← E_pos_neg G]
  have hA : AEMeasurable (fun ω => ∑ k, ENNReal.ofReal (c k) * a k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (ha k).const_mul _
  have hB : AEMeasurable (fun ω => ∑ k, ENNReal.ofReal (c k) * b k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (hb k).const_mul _
  have hp := fun ω => pw c (fun k => a k ω) (fun k => b k ω) hc
  refine E_eq_of (SA := ∑ k, ENNReal.ofReal (c k) * ∫⁻ ω, a k ω ∂P)
    (SB := ∑ k, ENNReal.ofReal (c k) * ∫⁻ ω, b k ω ∂P) ?_ hG.1 ?_ hG.2.1 ?_ hG.2.2 ?_
  · rw [← lintegral_wsum P c b hb, ← lintegral_wsum P c a ha, ← lintegral_add_right' _ hB,
      ← lintegral_add_right' _ hA]
    exact lintegral_congr fun ω => (hp ω).1
  · rw [← lintegral_wsum P c b hb]; exact lintegral_mono fun ω => (hp ω).2.1
  · rw [← lintegral_wsum P c a ha]; exact lintegral_mono fun ω => (hp ω).2.2
  · rcases hfin with h | h
    · left
      exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h k)
    · right
      exact ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h k)

end BertsekasShreve.ImperfectInfo.HL

-- ===== LSA1 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem isBorelSpace_prod {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (hA : IsBorelSpace A) (hB : IsBorelSpace B) : IsBorelSpace (A × B) := by
  obtain ⟨P, τP, hP, e, he, hre⟩ := hA
  obtain ⟨Q, τQ, hQ, f, hf, hrf⟩ := hB
  refine ⟨P × Q, inferInstance, inferInstance, Prod.map e f, he.prodMap hf, ?_⟩
  letI : MeasurableSpace P := borel P
  haveI : BorelSpace P := ⟨rfl⟩
  letI : MeasurableSpace Q := borel Q
  haveI : BorelSpace Q := ⟨rfl⟩
  have : (borel (P × Q)) = Prod.instMeasurableSpace := (Prod.borelSpace (α := P) (β := Q)).measurable_eq.symm
  rw [this, Set.range_prodMap]
  exact MeasurableSet.prod hre hrf

theorem toAS {X : Type} [TopologicalSpace X] (hX : IsBorelSpace X) :
    BertsekasShreve.AnalyticSelection.IsBorelSpace X := by
  obtain ⟨P, τP, hP, e, he, hre⟩ := hX
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable P
  exact ⟨⟨P, inferInstance, inferInstance, inferInstance, range e, hre, ⟨he.toHomeomorph⟩⟩⟩

theorem analytic_nullMeasurable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hX : IsBorelSpace X) {A : Set X} (hA : MeasureTheory.AnalyticSet A) (ν : Measure X)
    [IsProbabilityMeasure ν] : NullMeasurableSet A ν := by
  haveI := toAS hX
  exact BertsekasShreve.AnalyticSelection.analytic_universallyMeasurable A hA ν inferInstance

theorem nullMeasurable_of_lt {X : Type} [MeasurableSpace X] (f : X → EReal) (ν : Measure X)
    (h : ∀ r : ℝ, NullMeasurableSet {x | f x < r} ν) : NullMeasurable f ν := by
  refine measurable_of_Iio (δ := NullMeasurableSpace X ν) fun x => ?_
  induction x using EReal.rec with
  | bot =>
    show NullMeasurableSet (f ⁻¹' Iio ⊥) ν
    simp
  | coe r => exact h r
  | top =>
    have : f ⁻¹' Iio ⊤ = ⋃ n : ℕ, {x | f x < (n : ℝ)} := by
      ext x
      simp only [mem_preimage, mem_Iio, mem_iUnion, mem_setOf_eq]
      constructor
      · intro hx
        induction hx' : f x using EReal.rec with
        | bot => exact ⟨0, by simp⟩
        | top => rw [hx'] at hx; exact absurd hx (lt_irrefl _)
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          exact ⟨n, by exact_mod_cast hn⟩
      · rintro ⟨n, hn⟩; exact lt_of_lt_of_le hn le_top
    show NullMeasurableSet (f ⁻¹' Iio ⊤) ν
    rw [this]
    exact NullMeasurableSet.iUnion fun n => h n

open scoped Classical in
/-- the extension by `0` off `D` of a lower semianalytic function on `D`. -/
noncomputable def ext0 {X : Type} (D : Set X) (f : X → EReal) : X → EReal :=
  fun x => if x ∈ D then f x else 0

theorem lsa_nullMeasurable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hX : IsBorelSpace X) {D : Set X} {f : X → EReal} (hf : LowerSemianalyticOn f D)
    (ν : Measure X) [IsProbabilityMeasure ν] : NullMeasurable (ext0 D f) ν := by
  classical
  refine nullMeasurable_of_lt _ ν fun r => ?_
  have hset : {x | ext0 D f x < r} = {x | x ∈ D ∧ f x < (r : EReal)} ∪ (Dᶜ ∩ {_x | (0 : EReal) < r}) := by
    ext x
    by_cases hx : x ∈ D <;> simp [ext0, hx]
  rw [hset]
  refine (analytic_nullMeasurable hX (hf.2 r) ν).union ?_
  refine (analytic_nullMeasurable hX hf.1 ν).compl.inter ?_
  by_cases h0 : (0 : EReal) < r
  · simp [h0]
  · simp [h0]

theorem lsa_aemeasurable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hX : IsBorelSpace X) {D : Set X} {f : X → EReal} (hf : LowerSemianalyticOn f D)
    (ν : Measure X) [IsProbabilityMeasure ν] (hD : ∀ᵐ x ∂ν, x ∈ D) : AEMeasurable f ν := by
  have h1 := (lsa_nullMeasurable hX hf ν).aemeasurable
  refine h1.congr ?_
  filter_upwards [hD] with x hx
  simp [ext0, hx]

/-- sections of a null measurable set of full section measure. -/
theorem ae_mem_of_compProd {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure α)
    [IsFiniteMeasure ρ] (κ : Kernel α β) [IsMarkovKernel κ] (G : Set (α × β))
    (hG : NullMeasurableSet G (ρ ⊗ₘ κ)) (hsec : ∀ᵐ a ∂ρ, κ a {b | (a, b) ∈ G} = 1) :
    ∀ᵐ x ∂(ρ ⊗ₘ κ), x ∈ G := by
  obtain ⟨T, hTsup, hTm, hTae⟩ := hG.compl.exists_measurable_superset_ae_eq
  have hTG : (ρ ⊗ₘ κ) (T ∩ G) = 0 := by
    have : ((T ∩ G : Set (α × β)) : Set (α × β)) =ᵐ[ρ ⊗ₘ κ] ((Gᶜ ∩ G : Set (α × β)) : Set (α × β)) :=
      hTae.inter (ae_eq_refl G)
    rw [measure_congr this]; simp
  obtain ⟨N, hNsup, hNm, hN0⟩ := exists_measurable_superset_of_null hTG
  have hNa : ∀ᵐ a ∂ρ, κ a (Prod.mk a ⁻¹' N) = 0 := by
    rw [Measure.compProd_apply hNm] at hN0
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hNm)).1 hN0
  have hTa : ∀ᵐ a ∂ρ, κ a (Prod.mk a ⁻¹' T) = 0 := by
    filter_upwards [hNa, hsec] with a ha1 ha2
    have hmeas : MeasurableSet (Prod.mk a ⁻¹' T) := measurable_prodMk_left hTm
    have e := measure_inter_add_diff (μ := κ a) {b | (a, b) ∈ G} hmeas
    have h0 : κ a ({b | (a, b) ∈ G} ∩ Prod.mk a ⁻¹' T) = 0 :=
      measure_mono_null (fun b hb => hNsup ⟨hb.2, hb.1⟩) ha1
    rw [h0, zero_add, ha2] at e
    have h1 : κ a (Prod.mk a ⁻¹' T)ᶜ = 1 :=
      le_antisymm prob_le_one (e ▸ measure_mono (fun b hb => hb.2))
    rw [prob_compl_eq_one_sub hmeas] at h1
    have := prob_le_one (μ := κ a) (s := Prod.mk a ⁻¹' T)
    have h2 : κ a (Prod.mk a ⁻¹' T) ≠ ⊤ := measure_ne_top _ _
    by_contra hne
    have : 1 - κ a (Prod.mk a ⁻¹' T) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hne
    rw [h1] at this; exact lt_irrefl _ this
  have hT0 : (ρ ⊗ₘ κ) T = 0 := by
    rw [Measure.compProd_apply hTm]
    exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hTm)).2 hTa
  exact measure_mono_null hTsup hT0

end BertsekasShreve.ImperfectInfo.HL

-- ===== ISI2 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem secondCountable_of_isBorelSpace {X : Type} [TopologicalSpace X] (hX : IsBorelSpace X) :
    SecondCountableTopology X := by
  obtain ⟨P, τP, hP, e, he, hre⟩ := hX
  exact he.secondCountableTopology

variable {X : ℕ → Type} {C : Type} [∀ j, MeasurableSpace (X j)] [MeasurableSpace C]
variable {q : Measure (X 0)} {t : (j : ℕ) → Kernel (X j × C) (X (j + 1))}
  {μ : (n : ℕ) → Obs X C n → Measure C}
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem Good.ae_mem_stat {n k : ℕ} (hG : Good q t μ n) (hk : k ≤ n) {Y : Type}
    [MeasurableSpace Y] {F : Obs X C k → Y} (hF : Measurable F) (Γ : Set (Y × C))
    (hΓ : NullMeasurableSet Γ ((histLaw q t μ k).map (fun h => (F h.obs, h.control))))
    (hsec : ∀ o, μ k o {u | (F o, u) ∈ Γ} = 1) :
    ∀ᵐ x ∂((histLaw q t μ k).map (fun h => (F h.obs, h.control))), x ∈ Γ := by
  haveI := hG.prob k hk
  haveI : IsProbabilityMeasure ((histLaw q t μ k).map (fun h => h.obs)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  obtain ⟨κ, hκm, hκ⟩ := exists_kernel_ae_eq ((histLaw q t μ k).map (fun h => h.obs)) (μ k)
    (fun o => hG.μ_prob k o) (fun D hD => hG.μ_um k _ inferInstance D hD)
  have h1 := hG.obs_control_map hk κ hκ
  have hΦ : Measurable (Prod.map F (id : C → C)) := hF.prodMap measurable_id
  have e1 : (histLaw q t μ k).map (fun h => (F h.obs, h.control)) =
      (((histLaw q t μ k).map (fun h => h.obs)) ⊗ₘ κ).map (Prod.map F id) := by
    rw [← h1, Measure.map_map hΦ (by fun_prop)]; rfl
  rw [e1] at hΓ ⊢
  have hG' : NullMeasurableSet (Prod.map F id ⁻¹' Γ)
      (((histLaw q t μ k).map (fun h => h.obs)) ⊗ₘ κ) :=
    hΓ.preimage ⟨hΦ, Measure.AbsolutelyContinuous.rfl⟩
  have h2 := ae_mem_of_compProd _ κ _ hG' (by
    filter_upwards [hκ] with o ho
    rw [ho]; exact hsec o)
  rw [ae_iff]
  have hc : {a : Y × C | ¬ a ∈ Γ} = Γᶜ := rfl
  rw [hc, Measure.map_apply₀ hΦ.aemeasurable hΓ.compl]
  rw [ae_iff] at h2
  exact h2

theorem Good.coord_map {n : ℕ} (hG : Good q t μ n) (k : ℕ) :
    ∀ m, k + m ≤ n →
      (histLaw q t μ (k + m)).map (fun h => (h.1 ⟨k, by omega⟩, h.2 ⟨k, by omega⟩)) =
        marg (histLaw q t μ k)
  | 0, _ => rfl
  | m + 1, hm => by
    have e : (fun h : Hist X C (k + (m + 1)) => (h.1 ⟨k, by omega⟩, h.2 ⟨k, by omega⟩)) =
        (fun h : Hist X C (k + m) => (h.1 ⟨k, by omega⟩, h.2 ⟨k, by omega⟩)) ∘
          (fun h : Hist X C (k + m + 1) => h.prefix) := rfl
    rw [e, ← Measure.map_map (by fun_prop) measurable_prefix]
    erw [hG.prefix_map (m := k + m) (by omega)]
    exact hG.coord_map k m (by omega)

end BertsekasShreve.ImperfectInfo.HL

namespace BertsekasShreve.ImperfectInfo

open HL
open BertsekasShreve.BorelFinite (bsum)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem ISIModel.g_aemeas (M : ISIModel S C Z) (ν : Measure (S × C)) [IsProbabilityMeasure ν] :
    AEMeasurable M.g ν := by
  haveI := secondCountable_of_isBorelSpace M.borel_S
  haveI := secondCountable_of_isBorelSpace M.borel_C
  exact lsa_aemeasurable (isBorelSpace_prod M.borel_S M.borel_C) M.g_lsa ν
    (Filter.Eventually.of_forall fun x => trivial)

namespace SuffStat

variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)

theorem Γhat_null (k : ℕ) (hk : k < M.N) (ν : Measure (Y k × C)) (hν : IsProbabilityMeasure ν) :
    NullMeasurableSet (σ.Γhat k) ν := by
  haveI := hν
  haveI := σ.borel_Y k
  haveI := secondCountable_of_isBorelSpace (σ.isBorel_Y k)
  haveI := secondCountable_of_isBorelSpace M.borel_C
  exact analytic_nullMeasurable (isBorelSpace_prod (σ.isBorel_Y k) M.borel_C)
    (σ.Γhat_analytic k hk) ν

theorem ghat_aemeas (k : ℕ) (hk : k < M.N) (ν : Measure (Y k × C)) (hν1 : IsProbabilityMeasure ν)
    (hν : ∀ᵐ x ∂ν, x ∈ σ.Γhat k) : AEMeasurable (σ.ghat k) ν := by
  haveI := hν1
  haveI := σ.borel_Y k
  haveI := secondCountable_of_isBorelSpace (σ.isBorel_Y k)
  haveI := secondCountable_of_isBorelSpace M.borel_C
  exact lsa_aemeasurable (isBorelSpace_prod (σ.isBorel_Y k) M.borel_C) (σ.ghat_lsa k hk) ν hν

variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem isiMarg_ae_Γ (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (k : ℕ) (hk : k < M.N) :
    ∀ᵐ x ∂(σ.isiMarg π p k), x ∈ σ.Γhat k := by
  haveI := σ.isiMarg_prob π hπ p k
  have hG := M.good π hπ p k
  refine hG.ae_mem_stat le_rfl (σ.measurable_stat p k) (σ.Γhat k)
    (σ.Γhat_null k hk _ (σ.isiMarg_prob π hπ p k)) ?_
  intro o
  have : {u | (σ.η k (p, ISIModel.infoOf o), u) ∈ σ.Γhat k} = M.U k (ISIModel.infoOf o) := by
    rw [σ.U_eq_Uhat k hk p]; rfl
  rw [this]
  exact hπ.2 k hk p _

theorem psiMarg_ae_Γ [MeasurableSingletonClass (Y 0)] (μ) (hμ : σ.IsPolicy μ)
    (q : Measure (Y 0)) [IsProbabilityMeasure q] (k : ℕ) (hk : k < M.N) :
    ∀ᵐ x ∂(σ.psiMarg μ q k), x ∈ σ.Γhat k := by
  haveI := σ.psiMarg_prob μ hμ q k (by omega)
  have hG := σ.psi_good μ hμ q
  have hF : Measurable (fun o : Obs Y C k => o.1 (Fin.last k)) :=
    (measurable_pi_apply _).comp measurable_fst
  exact hG.ae_mem_stat (by omega) hF (σ.Γhat k)
    (σ.Γhat_null k hk _ (σ.psiMarg_prob μ hμ q k (by omega))) (fun o => hμ.2 k hk o)

/-- the extended integral along a pushforward, for an a.e.-measurable integrand. -/
theorem extIntegral_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    {G : α → β} (hG : Measurable G) {f : β → EReal} (hf : AEMeasurable f (P.map G)) :
    extIntegral (P.map G) f = extIntegral P (f ∘ G) := by
  have h1 : AEMeasurable (fun x => posPart (f x)) (P.map G) :=
    (by unfold posPart; fun_prop : Measurable fun x : EReal => posPart x).comp_aemeasurable hf
  have h2 : AEMeasurable (fun x => negPart (f x)) (P.map G) :=
    (by unfold negPart; fun_prop : Measurable fun x : EReal => negPart x).comp_aemeasurable hf
  rw [extIntegral_eq_E, extIntegral_eq_E, lintegral_map' h1 hG.aemeasurable,
    lintegral_map' h2 hG.aemeasurable]
  rfl

end SuffStat

end BertsekasShreve.ImperfectInfo

-- ===== ISI3 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {X : ℕ → Type} {C : Type} [∀ j, MeasurableSpace (X j)] [MeasurableSpace C]
variable {q : Measure (X 0)} {t : (j : ℕ) → Kernel (X j × C) (X (j + 1))}
  {μ : (n : ℕ) → Obs X C n → Measure C}
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem Good.coord_map' {n : ℕ} (hG : Good q t μ n) (k n' : ℕ) (hk : k ≤ n') (hn' : n' ≤ n) :
    (histLaw q t μ n').map (fun h => (h.1 ⟨k, by omega⟩, h.2 ⟨k, by omega⟩)) =
      marg (histLaw q t μ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact hG.coord_map k m hn'

end BertsekasShreve.ImperfectInfo.HL

namespace BertsekasShreve.ImperfectInfo

open HL
open BertsekasShreve.BorelFinite (bsum)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

namespace SuffStat

variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem measurable_posPart : Measurable (fun x : EReal => posPart x) := by unfold posPart; fun_prop
theorem measurable_negPart : Measurable (fun x : EReal => negPart x) := by unfold negPart; fun_prop

/-- per-stage integrals of the (ISI) costs along the horizon. -/
theorem lint_stage (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (φ : EReal → ℝ≥0∞)
    (hφ : Measurable φ) (k : Fin (M.N - 1 + 1)) :
    ∫⁻ h, φ (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) =
      ∫⁻ h, φ (M.g (h.state.1, h.control)) ∂(M.law π p k) := by
  have hG := M.good π hπ p (M.N - 1)
  have hk : (k : ℕ) ≤ M.N - 1 := by omega
  haveI : IsProbabilityMeasure (M.law π p k) := hG.prob k hk
  haveI : IsProbabilityMeasure (marg (M.law π p k)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hgm : AEMeasurable (fun x : (S × Z) × C => φ (M.g (x.1.1, x.2))) (marg (M.law π p k)) := by
    haveI : IsProbabilityMeasure ((marg (M.law π p k)).map (fun x : (S × Z) × C => (x.1.1, x.2))) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    exact hφ.comp_aemeasurable ((M.g_aemeas _).comp_measurable (by fun_prop))
  have e := hG.coord_map' k (M.N - 1) hk le_rfl
  have hc : Measurable (fun h : Hist (fun _ => S × Z) C (M.N - 1) => (h.1 k, h.2 k)) := by
    fun_prop
  calc ∫⁻ h, φ (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1))
      = ∫⁻ x, φ (M.g (x.1.1, x.2)) ∂((M.law π p (M.N - 1)).map (fun h => (h.1 k, h.2 k))) := by
        rw [lintegral_map' (by unfold ISIModel.law; rw [e]; exact hgm) hc.aemeasurable]
    _ = ∫⁻ x, φ (M.g (x.1.1, x.2)) ∂(marg (M.law π p k)) := by
        unfold ISIModel.law; rw [e]
    _ = ∫⁻ h, φ (M.g (h.state.1, h.control)) ∂(M.law π p k) := by
        unfold marg; rw [lintegral_map' hgm (by fun_prop)]

theorem stage_fin_neg (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (h : M.Fplus)
    (k : Fin (M.N - 1 + 1)) :
    ∫⁻ h, negPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) ≠ ⊤ := by
  have hc : ENNReal.ofReal (M.α ^ (k : ℕ)) ≠ 0 := by
    simpa using pow_pos M.α_pos (k : ℕ)
  have h1 := h π hπ p
  have h2 : ENNReal.ofReal (M.α ^ (k : ℕ)) *
      ∫⁻ h, negPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) ≤
      ∫⁻ h, (∑ k : Fin (M.N - 1 + 1), ENNReal.ofReal (M.α ^ (k : ℕ)) *
        negPart (M.g ((h.1 k).1, h.2 k))) ∂(M.law π p (M.N - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun h => Finset.single_le_sum
      (f := fun k : Fin (M.N - 1 + 1) => ENNReal.ofReal (M.α ^ (k : ℕ)) *
        negPart (M.g ((h.1 k).1, h.2 k))) (fun _ _ => bot_le) (Finset.mem_univ k)
  exact fun htop => absurd (lt_of_le_of_lt h2 h1) (by rw [htop, ENNReal.mul_top hc]; exact lt_irrefl _)

theorem stage_fin_pos (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (h : M.Fminus)
    (k : Fin (M.N - 1 + 1)) :
    ∫⁻ h, posPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) ≠ ⊤ := by
  have hc : ENNReal.ofReal (M.α ^ (k : ℕ)) ≠ 0 := by
    simpa using pow_pos M.α_pos (k : ℕ)
  have h1 := h π hπ p
  have h2 : ENNReal.ofReal (M.α ^ (k : ℕ)) *
      ∫⁻ h, posPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) ≤
      ∫⁻ h, (∑ k : Fin (M.N - 1 + 1), ENNReal.ofReal (M.α ^ (k : ℕ)) *
        posPart (M.g ((h.1 k).1, h.2 k))) ∂(M.law π p (M.N - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun h => Finset.single_le_sum
      (f := fun k : Fin (M.N - 1 + 1) => ENNReal.ofReal (M.α ^ (k : ℕ)) *
        posPart (M.g ((h.1 k).1, h.2 k))) (fun _ _ => bot_le) (Finset.mem_univ k)
  exact fun htop => absurd (lt_of_le_of_lt h2 h1) (by rw [htop, ENNReal.mul_top hc]; exact lt_irrefl _)

/-- The (ISI) cost of any policy is the discounted sum of the expected reduced costs
`∫ ĝ_k d(isiMarg k)` (finite horizon, under (F⁺) or (F⁻)). -/
theorem cost_eq_bsum (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (hF : M.Fplus ∨ M.Fminus) :
    M.cost π p = bsum (List.ofFn fun k : Fin M.N =>
      ((M.α ^ (k : ℕ) : ℝ) : EReal) * extIntegral (σ.isiMarg π p k) (σ.ghat k)) := by
  have hG := M.good π hπ p (M.N - 1)
  haveI hP : IsProbabilityMeasure (M.law π p (M.N - 1)) := hG.prob _ le_rfl
  have hN : M.N - 1 + 1 = M.N := by have := M.N_pos; omega
  -- aemeasurability of the stage costs
  have hae : ∀ k : Fin (M.N - 1 + 1),
      AEMeasurable (fun h : Hist (fun _ => S × Z) C (M.N - 1) => M.g ((h.1 k).1, h.2 k))
        (M.law π p (M.N - 1)) := by
    intro k
    haveI : IsProbabilityMeasure ((M.law π p (M.N - 1)).map
        (fun h : Hist (fun _ => S × Z) C (M.N - 1) => ((h.1 k).1, h.2 k))) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    exact (M.g_aemeas _).comp_measurable (by fun_prop)
  have hfin : (∀ k : Fin (M.N - 1 + 1),
      ∫⁻ h, negPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) ≠ ⊤) ∨
      (∀ k : Fin (M.N - 1 + 1),
      ∫⁻ h, posPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)) ≠ ⊤) := by
    rcases hF with h | h
    · exact Or.inl fun k => stage_fin_neg π hπ p h k
    · exact Or.inr fun k => stage_fin_pos π hπ p h k
  -- step 1: linearity
  have step1 : M.cost π p = bsum (List.ofFn fun k : Fin (M.N - 1 + 1) =>
      ((M.α ^ (k : ℕ) : ℝ) : EReal) *
        E (∫⁻ h, posPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)))
          (∫⁻ h, negPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)))) := by
    unfold ISIModel.cost
    have : (fun h : Hist (fun _ => S × Z) C (M.N - 1) =>
        bsum (List.ofFn fun k : Fin (M.N - 1 + 1) =>
          ((M.α ^ (k : ℕ) : ℝ) : EReal) * M.g ((h.1 k).1, h.2 k))) =
        (fun h => bsum (List.ofFn fun k : Fin (M.N - 1 + 1) =>
          ((M.α ^ (k : ℕ) : ℝ) : EReal) *
            E (posPart (M.g ((h.1 k).1, h.2 k))) (negPart (M.g ((h.1 k).1, h.2 k))))) := by
      funext h; simp only [E_pos_neg]
    rw [this]
    refine extIntegral_bsum _ (fun k : Fin (M.N - 1 + 1) => M.α ^ (k : ℕ))
      (fun k => pow_pos M.α_pos _) _ _
      (fun k => measurable_posPart.comp_aemeasurable (hae k))
      (fun k => measurable_negPart.comp_aemeasurable (hae k)) hfin
  -- step 2: each stage
  have step2 : ∀ k : Fin (M.N - 1 + 1),
      E (∫⁻ h, posPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1)))
          (∫⁻ h, negPart (M.g ((h.1 k).1, h.2 k)) ∂(M.law π p (M.N - 1))) =
        extIntegral (σ.isiMarg π p k) (σ.ghat k) := by
    intro k
    have hkN : (k : ℕ) < M.N := by omega
    rw [lint_stage π hπ p _ measurable_posPart k, lint_stage π hπ p _ measurable_negPart k,
      ← extIntegral_eq_E]
    have hQI : QuasiIntegrable (M.law π p k) (fun h => M.g (h.state.1, h.control)) := by
      rcases hfin with h | h
      · right
        have := h k
        rw [lint_stage π hπ p _ measurable_negPart k] at this
        exact lt_top_iff_ne_top.2 this
      · left
        have := h k
        rw [lint_stage π hπ p _ measurable_posPart k] at this
        exact lt_top_iff_ne_top.2 this
    have hc := σ.cond_cost k hkN π hπ p hQI univ MeasurableSet.univ
    simp only [mem_univ, setOf_true, Measure.restrict_univ] at hc
    rw [hc]
    rw [isiMarg, extIntegral_map _ (σ.measurable_G0 p k)]
    · rfl
    · exact σ.ghat_aemeas k hkN _ (σ.isiMarg_prob π hπ p k) (σ.isiMarg_ae_Γ π hπ p k hkN)
  rw [step1]
  simp_rw [step2]
  rw [List.ofFn_congr hN]
  rfl

end SuffStat

end BertsekasShreve.ImperfectInfo

-- ===== PSI1 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem kint {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (q : Measure α)
    (K : Kernel α β) {f : β → ℝ≥0∞} (hf : AEMeasurable f (K ∘ₘ q)) :
    AEMeasurable (fun y => ∫⁻ x, f x ∂(K y)) q ∧
      ∫⁻ y, ∫⁻ x, f x ∂(K y) ∂q = ∫⁻ x, f x ∂(K ∘ₘ q) := by
  have h1 : ∀ᵐ y ∂q, ∫⁻ x, f x ∂(K y) = ∫⁻ x, hf.mk f x ∂(K y) := by
    filter_upwards [Measure.ae_ae_of_ae_comp hf.ae_eq_mk] with y hy
    exact lintegral_congr_ae hy
  refine ⟨(hf.measurable_mk.lintegral_kernel (κ := K)).aemeasurable.congr
    (h1.mono fun y hy => hy.symm), ?_⟩
  rw [lintegral_congr_ae h1, Measure.lintegral_bind (Kernel.aemeasurable _) hf]
  exact (lintegral_congr_ae h1).symm

theorem extIntegral_congr_ae {α : Type} [MeasurableSpace α] (ν : Measure α) {f g : α → EReal}
    (h : f =ᵐ[ν] g) : extIntegral ν f = extIntegral ν g := by
  have hp : ∫⁻ a, posPart (f a) ∂ν = ∫⁻ a, posPart (g a) ∂ν :=
    lintegral_congr_ae (h.mono fun a ha => by simp [ha])
  have hn : ∫⁻ a, negPart (f a) ∂ν = ∫⁻ a, negPart (g a) ∂ν :=
    lintegral_congr_ae (h.mono fun a ha => by simp [ha])
  unfold extIntegral
  rw [hp, hn]

end BertsekasShreve.ImperfectInfo.HL

namespace BertsekasShreve.ImperfectInfo

open HL
open BertsekasShreve.BorelFinite (bsum)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

namespace SuffStat

variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C] [MeasurableSingletonClass (Y 0)]

theorem ghat_sc_aemeas (μ) (hμ : σ.IsPolicy μ) (q : Measure (Y 0)) [IsProbabilityMeasure q]
    (k : ℕ) (hk : k < M.N) (φ : EReal → ℝ≥0∞) (hφ : Measurable φ) :
    AEMeasurable (fun h : Hist Y C k => φ (σ.ghat k (h.state, h.control))) (σ.lawHat μ q k) := by
  have h1 := σ.ghat_aemeas k hk _ (σ.psiMarg_prob μ hμ q k (by omega)) (σ.psiMarg_ae_Γ μ hμ q k hk)
  exact hφ.comp_aemeasurable (h1.comp_measurable (by fun_prop))

/-- `∫ Ĵ_{N,π̂} dq = ∑_k α^k ∫ ĝ_k d(psiMarg k)`, when the integrals of all `ĝ_k⁻` (or all
`ĝ_k⁺`) against the marginals are finite. -/
theorem int_costHat (μ) (hμ : σ.IsPolicy μ) (q : Measure (Y 0)) [IsProbabilityMeasure q]
    (hfin : (∀ k < M.N, ∫⁻ x, negPart (σ.ghat k x) ∂(σ.psiMarg μ q k) ≠ ⊤) ∨
      (∀ k < M.N, ∫⁻ x, posPart (σ.ghat k x) ∂(σ.psiMarg μ q k) ≠ ⊤)) :
    extIntegral q (σ.costHat μ) = bsum (List.ofFn fun k : Fin M.N =>
      ((M.α ^ (k : ℕ) : ℝ) : EReal) * extIntegral (σ.psiMarg μ q k) (σ.ghat k)) := by
  have hG := σ.psi_good μ hμ q
  choose K hKm hKae hKq using hG.exists_mix
  have hk' : ∀ k : Fin M.N, (k : ℕ) ≤ M.N - 1 := fun k => by omega
  let a : Fin M.N → Y 0 → ℝ≥0∞ := fun k y =>
    ∫⁻ h, posPart (σ.ghat k (h.state, h.control)) ∂(K k (hk' k) y)
  let b : Fin M.N → Y 0 → ℝ≥0∞ := fun k y =>
    ∫⁻ h, negPart (σ.ghat k (h.state, h.control)) ∂(K k (hk' k) y)
  have hall : ∀ᵐ y ∂q, ∀ k : Fin M.N, σ.lawHat μ (Measure.dirac y) k = K k (hk' k) y :=
    ae_all_iff.2 fun k => (hKae k (hk' k)).mono fun y hy => hy.symm
  have step1 : extIntegral q (σ.costHat μ) = extIntegral q (fun y =>
      bsum (List.ofFn fun k : Fin M.N => ((M.α ^ (k : ℕ) : ℝ) : EReal) * E (a k y) (b k y))) := by
    refine extIntegral_congr_ae q ?_
    filter_upwards [hall] with y hy
    unfold costHat
    congr 1
    refine List.ofFn_inj.2 (funext fun k => ?_)
    rw [hy k, extIntegral_eq_E]
  have hkint : ∀ (k : Fin M.N) (φ : EReal → ℝ≥0∞), Measurable φ →
      AEMeasurable (fun y => ∫⁻ h, φ (σ.ghat k (h.state, h.control)) ∂(K k (hk' k) y)) q ∧
      ∫⁻ y, ∫⁻ h, φ (σ.ghat k (h.state, h.control)) ∂(K k (hk' k) y) ∂q =
        ∫⁻ x, φ (σ.ghat k x) ∂(σ.psiMarg μ q k) := by
    intro k φ hφ
    have hf : AEMeasurable (fun h : Hist Y C k => φ (σ.ghat k (h.state, h.control)))
        (K k (hk' k) ∘ₘ q) := by
      rw [hKq k (hk' k)]; exact σ.ghat_sc_aemeas μ hμ q k k.2 φ hφ
    obtain ⟨h1, h2⟩ := kint q (K k (hk' k)) hf
    refine ⟨h1, h2.trans ?_⟩
    rw [hKq k (hk' k), psiMarg, marg, lintegral_map' _ (by fun_prop)]
    · rfl
    · have := σ.ghat_aemeas k k.2 _ (σ.psiMarg_prob μ hμ q k (by omega))
        (σ.psiMarg_ae_Γ μ hμ q k k.2)
      exact hφ.comp_aemeasurable this
  rw [step1, extIntegral_bsum q (fun k : Fin M.N => M.α ^ (k : ℕ)) (fun k => pow_pos M.α_pos _) a b
    (fun k => (hkint k _ measurable_posPart).1) (fun k => (hkint k _ measurable_negPart).1)]
  · congr 1
    refine List.ofFn_inj.2 (funext fun k => ?_)
    simp only [a, b]
    rw [(hkint k _ measurable_posPart).2, (hkint k _ measurable_negPart).2, extIntegral_eq_E]
  · rcases hfin with h | h
    · left; intro k
      simp only [b]; rw [(hkint k _ measurable_negPart).2]; exact h k k.2
    · right; intro k
      simp only [a]; rw [(hkint k _ measurable_posPart).2]; exact h k k.2

end SuffStat

end BertsekasShreve.ImperfectInfo

-- ===== PSI2 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo

open HL
open BertsekasShreve.BorelFinite (bsum)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

namespace SuffStat

variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)
variable [MeasurableSpace.CountablyGenerated C] [Nonempty C]

theorem E_ge_neg (x y : ℝ≥0∞) : -(y : EReal) ≤ E x y := by
  unfold E
  split_ifs
  · exact le_top
  · rw [sub_eq_add_neg]
    exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg x)

theorem E_ne_top (x y : ℝ≥0∞) (hx : x ≠ ⊤) : E x y ≠ ⊤ := by
  unfold E
  rw [if_neg hx, ← ENNReal.ofReal_toReal hx, EReal.coe_ennreal_ofReal]
  by_cases hy : y = ⊤
  · rw [hy]; simp
  · rw [← ENNReal.ofReal_toReal hy, EReal.coe_ennreal_ofReal, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

theorem ghat_fin_neg (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (k : ℕ) (hk : k < M.N)
    (hF : M.Fplus) : ∫⁻ x, negPart (σ.ghat k x) ∂(σ.isiMarg π p k) ≠ ⊤ := by
  have hG := M.good π hπ p k
  haveI hP : IsProbabilityMeasure (M.law π p k) := hG.prob k le_rfl
  haveI hL := σ.isiMarg_prob π hπ p k
  have hĝ := σ.ghat_aemeas k hk _ hL (σ.isiMarg_ae_Γ π hπ p k hk)
  have hG0 := σ.measurable_G0 p k
  have kk : (⟨k, by omega⟩ : Fin (M.N - 1 + 1)) = ⟨k, by omega⟩ := rfl
  have e_neg := lint_stage π hπ p _ measurable_negPart ⟨k, by omega⟩
  have e_pos := lint_stage π hπ p _ measurable_posPart ⟨k, by omega⟩
  -- the stage integral over restricted measures
  have restr : ∀ (A : Set (Y k × C)), MeasurableSet A → ∀ φ : EReal → ℝ≥0∞, Measurable φ →
      ∫⁻ h, φ (σ.ghat k (σ.η k (p, ISIModel.infoOf h.obs), h.control))
        ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}) =
      ∫⁻ x in A, φ (σ.ghat k x) ∂(σ.isiMarg π p k) := by
    intro A hA φ hφ
    have : {h : Hist (fun _ => S × Z) C k | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A} =
        (fun h => (σ.η k (p, ISIModel.infoOf h.obs), h.control)) ⁻¹' A := rfl
    rw [this, isiMarg, Measure.restrict_map hG0 hA]
    rw [lintegral_map' _ hG0.aemeasurable]
    rw [← Measure.restrict_map hG0 hA]
    exact hφ.comp_aemeasurable (hĝ.restrict)
  have hQ := stage_fin_neg π hπ p hF ⟨k, by omega⟩
  rw [e_neg] at hQ
  have hQI : QuasiIntegrable (M.law π p k) (fun h => M.g (h.state.1, h.control)) :=
    Or.inr (lt_top_iff_ne_top.2 hQ)
  have hA0 : NullMeasurableSet {x | σ.ghat k x < 0} (σ.isiMarg π p k) :=
    hĝ.nullMeasurable measurableSet_Iio
  obtain ⟨A, hAsub, hAm, hAeq⟩ := hA0.exists_measurable_subset_ae_eq
  have hc := σ.cond_cost k hk π hπ p hQI A hAm
  rw [extIntegral_eq_E, extIntegral_eq_E, restr A hAm _ measurable_posPart,
    restr A hAm _ measurable_negPart] at hc
  have h1 : ∫⁻ x in A, posPart (σ.ghat k x) ∂(σ.isiMarg π p k) = 0 := by
    refine setLIntegral_eq_zero_iff' ?_ ?_ |>.2 ?_
    · exact hAm
    · exact (measurable_posPart.comp_aemeasurable hĝ).restrict
    · refine Filter.Eventually.of_forall fun x hx => ?_
      have : σ.ghat k x < 0 := hAsub hx
      simp [posPart, EReal.toENNReal_of_nonpos this.le]
  have h2 : ∫⁻ x in A, negPart (σ.ghat k x) ∂(σ.isiMarg π p k) =
      ∫⁻ x, negPart (σ.ghat k x) ∂(σ.isiMarg π p k) := by
    conv_rhs => rw [← lintegral_add_compl _ hAm]
    have : ∫⁻ x in Aᶜ, negPart (σ.ghat k x) ∂(σ.isiMarg π p k) = 0 := by
      refine setLIntegral_eq_zero_iff' hAm.compl
        ((measurable_negPart.comp_aemeasurable hĝ).restrict) |>.2 ?_
      have hmem : ∀ᵐ x ∂(σ.isiMarg π p k), x ∈ {x | σ.ghat k x < 0} → x ∈ A := by
        filter_upwards [hAeq.mem_iff] with x hx using hx.2
      filter_upwards [hmem] with x hx hxA
      have : 0 ≤ σ.ghat k x := by
        by_contra hlt; exact hxA (hx (not_le.1 hlt))
      have h' : -σ.ghat k x ≤ 0 := by
        simpa using (EReal.neg_le_neg_iff (a := σ.ghat k x) (b := 0)).2 this
      simp [negPart, EReal.toENNReal_of_nonpos h']
    rw [this, add_zero]
  rw [h1, h2] at hc
  have hle : ∫⁻ h, negPart (M.g (h.state.1, h.control))
      ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}) ≤
      ∫⁻ h, negPart (M.g (h.state.1, h.control)) ∂(M.law π p k) :=
    lintegral_mono' Measure.restrict_le_self le_rfl
  have hge := E_ge_neg (∫⁻ h, posPart (M.g (h.state.1, h.control))
      ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}))
    (∫⁻ h, negPart (M.g (h.state.1, h.control))
      ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}))
  rw [hc] at hge
  simp only [E, ENNReal.zero_ne_top, if_false, EReal.coe_ennreal_zero, zero_sub,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hge
  exact ne_top_of_le_ne_top hQ (hge.trans hle)

theorem ghat_fin_pos (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) (k : ℕ) (hk : k < M.N)
    (hF : M.Fminus) : ∫⁻ x, posPart (σ.ghat k x) ∂(σ.isiMarg π p k) ≠ ⊤ := by
  have hG := M.good π hπ p k
  haveI hP : IsProbabilityMeasure (M.law π p k) := hG.prob k le_rfl
  haveI hL := σ.isiMarg_prob π hπ p k
  have hĝ := σ.ghat_aemeas k hk _ hL (σ.isiMarg_ae_Γ π hπ p k hk)
  have hG0 := σ.measurable_G0 p k
  have kk : (⟨k, by omega⟩ : Fin (M.N - 1 + 1)) = ⟨k, by omega⟩ := rfl
  have e_neg := lint_stage π hπ p _ measurable_negPart ⟨k, by omega⟩
  have e_pos := lint_stage π hπ p _ measurable_posPart ⟨k, by omega⟩
  -- the stage integral over restricted measures
  have restr : ∀ (A : Set (Y k × C)), MeasurableSet A → ∀ φ : EReal → ℝ≥0∞, Measurable φ →
      ∫⁻ h, φ (σ.ghat k (σ.η k (p, ISIModel.infoOf h.obs), h.control))
        ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}) =
      ∫⁻ x in A, φ (σ.ghat k x) ∂(σ.isiMarg π p k) := by
    intro A hA φ hφ
    have : {h : Hist (fun _ => S × Z) C k | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A} =
        (fun h => (σ.η k (p, ISIModel.infoOf h.obs), h.control)) ⁻¹' A := rfl
    rw [this, isiMarg, Measure.restrict_map hG0 hA]
    rw [lintegral_map' _ hG0.aemeasurable]
    rw [← Measure.restrict_map hG0 hA]
    exact hφ.comp_aemeasurable (hĝ.restrict)
  have hQ := stage_fin_pos π hπ p hF ⟨k, by omega⟩
  rw [e_pos] at hQ
  have hQI : QuasiIntegrable (M.law π p k) (fun h => M.g (h.state.1, h.control)) :=
    Or.inl (lt_top_iff_ne_top.2 hQ)
  have hA0 : NullMeasurableSet {x | 0 < σ.ghat k x} (σ.isiMarg π p k) :=
    hĝ.nullMeasurable measurableSet_Ioi
  obtain ⟨A, hAsub, hAm, hAeq⟩ := hA0.exists_measurable_subset_ae_eq
  have hc := σ.cond_cost k hk π hπ p hQI A hAm
  rw [extIntegral_eq_E, extIntegral_eq_E, restr A hAm _ measurable_posPart,
    restr A hAm _ measurable_negPart] at hc
  have h2 : ∫⁻ x in A, posPart (σ.ghat k x) ∂(σ.isiMarg π p k) =
      ∫⁻ x, posPart (σ.ghat k x) ∂(σ.isiMarg π p k) := by
    conv_rhs => rw [← lintegral_add_compl _ hAm]
    have : ∫⁻ x in Aᶜ, posPart (σ.ghat k x) ∂(σ.isiMarg π p k) = 0 := by
      refine setLIntegral_eq_zero_iff' hAm.compl
        ((measurable_posPart.comp_aemeasurable hĝ).restrict) |>.2 ?_
      have hmem : ∀ᵐ x ∂(σ.isiMarg π p k), x ∈ {x | 0 < σ.ghat k x} → x ∈ A := by
        filter_upwards [hAeq.mem_iff] with x hx using hx.2
      filter_upwards [hmem] with x hx hxA
      have : σ.ghat k x ≤ 0 := by
        by_contra hlt; exact hxA (hx (not_le.1 hlt))
      simp [posPart, EReal.toENNReal_of_nonpos this]
    rw [this, add_zero]
  rw [h2] at hc
  intro htop
  have hne := E_ne_top (∫⁻ h, posPart (M.g (h.state.1, h.control))
      ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}))
    (∫⁻ h, negPart (M.g (h.state.1, h.control))
      ∂((M.law π p k).restrict {h | (σ.η k (p, ISIModel.infoOf h.obs), h.control) ∈ A}))
    (ne_top_of_le_ne_top hQ (lintegral_mono' Measure.restrict_le_self le_rfl))
  rw [hc, htop] at hne
  exact hne (by simp [E])


end SuffStat

end BertsekasShreve.ImperfectInfo

-- ===== P102 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo

open HL

namespace SuffStat

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)

theorem hfin_of (hF : M.Fplus ∨ M.Fminus) [MeasurableSpace.CountablyGenerated C] [Nonempty C]
    (π) (hπ : M.IsPolicy π) (p : ProbabilityMeasure S) :
    (∀ k < M.N, ∫⁻ x, negPart (σ.ghat k x) ∂(σ.isiMarg π p k) ≠ ⊤) ∨
      (∀ k < M.N, ∫⁻ x, posPart (σ.ghat k x) ∂(σ.isiMarg π p k) ≠ ⊤) := by
  rcases hF with h | h
  · exact Or.inl fun k hk => σ.ghat_fin_neg π hπ p k hk h
  · exact Or.inr fun k hk => σ.ghat_fin_pos π hπ p k hk h

theorem prop_10_2_aux (hF : M.Fplus ∨ M.Fminus) (p : ProbabilityMeasure S)
    (μ : (k : ℕ) → Y k → ProbabilityMeasure C) (hμ : σ.IsMarkovPolicy μ) :
    M.cost (σ.toISI μ) p = extIntegral (σ.phi p) (σ.costHat (markovToPolicy μ)) := by
  haveI := M.cg
  haveI := M.nonemptyC
  haveI := σ.msc0
  have hπ := σ.toISI_isPolicy μ hμ
  have hμ' := σ.markov_isPolicy μ hμ
  have hmarg := σ.isiMarg_eq_psiMarg μ hμ p
  have hfin := σ.hfin_of hF _ hπ p
  have hfin' : (∀ k < M.N, ∫⁻ x, negPart (σ.ghat k x) ∂(σ.psiMarg (markovToPolicy μ) (σ.phi p) k) ≠ ⊤) ∨
      (∀ k < M.N, ∫⁻ x, posPart (σ.ghat k x) ∂(σ.psiMarg (markovToPolicy μ) (σ.phi p) k) ≠ ⊤) := by
    rcases hfin with h | h
    · exact Or.inl fun k hk => (hmarg k (by omega)) ▸ h k hk
    · exact Or.inr fun k hk => (hmarg k (by omega)) ▸ h k hk
  rw [σ.cost_eq_bsum _ hπ p hF, σ.int_costHat _ hμ' (σ.phi p) hfin']
  congr 1
  refine List.ofFn_inj.2 (funext fun k => ?_)
  rw [hmarg k (by omega)]

end SuffStat

end BertsekasShreve.ImperfectInfo

-- ===== SEL =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo.HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem analMeas_null {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (hX : IsBorelSpace X) {E : Set X}
    (hE : BertsekasShreve.AnalyticSelection.IsAnalyticallyMeasurable E) (ν : Measure X)
    [IsProbabilityMeasure ν] : NullMeasurableSet E ν := by
  have hle : BertsekasShreve.AnalyticSelection.analyticSigmaAlgebra X ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace X ν)) := by
    refine MeasurableSpace.generateFrom_le fun A hA => ?_
    exact analytic_nullMeasurable hX hA ν
  exact hle E hE

/-- a universally measurable selector of an analytic set with full projection. -/
theorem exists_um_selector {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (hX : IsBorelSpace X)
    (hY : IsBorelSpace Y) (A : Set (X × Y)) (hA : MeasureTheory.AnalyticSet A)
    (hproj : Prod.fst '' A = univ) :
    ∃ s : X → Y, (∀ ν : Measure X, IsProbabilityMeasure ν → NullMeasurable s ν) ∧
      ∀ x, (x, s x) ∈ A := by
  haveI := toAS hX
  haveI := toAS hY
  obtain ⟨φ, hφm, hφA⟩ := BertsekasShreve.AnalyticSelection.jankov_von_neumann A hA
  have hmem : ∀ x : X, x ∈ Prod.fst '' A := fun x => hproj ▸ mem_univ x
  refine ⟨fun x => φ ⟨x, hmem x⟩, fun ν hν => ?_, fun x => hφA ⟨x, hmem x⟩⟩
  intro B hB
  have : (fun x => φ ⟨x, hmem x⟩) ⁻¹' B = Subtype.val '' (φ ⁻¹' B) := by
    ext x
    constructor
    · intro hx; exact ⟨⟨x, hmem x⟩, hx, rfl⟩
    · rintro ⟨⟨y, hy⟩, hyB, rfl⟩; exact hyB
  rw [this]
  exact analMeas_null hX (hφm.2 B hB) ν

end BertsekasShreve.ImperfectInfo.HL

-- ===== L102 =====

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace BertsekasShreve.ImperfectInfo

open HL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SuffStat

variable {S C Z : Type}
  [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
variable {M : ISIModel S C Z} {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)]
  [∀ k, MeasurableSpace (Y k)] (σ : SuffStat M Y)

theorem ae_one_of_lintegral {α : Type} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {f : α → ℝ≥0∞} (hf : Measurable f) (hle : ∀ a, f a ≤ 1) (h1 : ∫⁻ a, f a ∂ν = 1) :
    ∀ᵐ a ∂ν, f a = 1 := by
  have h2 : ∫⁻ a, (1 - f a) ∂ν = 0 := by
    rw [lintegral_sub' hf.aemeasurable (by rw [h1]; exact ENNReal.one_ne_top)
      (Filter.Eventually.of_forall hle), h1]
    simp
  have h3 := (lintegral_eq_zero_iff (measurable_const.sub hf)).1 h2
  filter_upwards [h3] with a ha
  have : 1 - f a = 0 := ha
  exact le_antisymm (hle a) (tsub_eq_zero_iff_le.1 this)

theorem lemma_10_2_aux (hF : M.Fplus ∨ M.Fminus) (p : ProbabilityMeasure S)
    (π : (k : ℕ) → ProbabilityMeasure S × Info Z C k → ProbabilityMeasure C)
    (hπ : M.IsPolicy π) :
    ∃ μ : (k : ℕ) → Y k → ProbabilityMeasure C, σ.IsMarkovPolicy μ ∧
      M.cost π p = extIntegral (σ.phi p) (σ.costHat (markovToPolicy μ)) := by
  classical
  haveI hSC : StandardBorelSpace C := standardBorel_of_isBorelSpace M.borel_C
  haveI := M.nonemptyC
  haveI := σ.msc0
  haveI hL : ∀ k, IsProbabilityMeasure (σ.isiMarg π p k) := fun k => σ.isiMarg_prob π hπ p k
  -- selectors
  have hsel : ∀ k, k < M.N → ∃ s : Y k → C,
      (∀ ν : Measure (Y k), IsProbabilityMeasure ν → NullMeasurable s ν) ∧
        ∀ y, (y, s y) ∈ σ.Γhat k := by
    intro k hk
    haveI := σ.borel_Y k
    exact exists_um_selector (σ.isBorel_Y k) M.borel_C _ (σ.Γhat_analytic k hk) (σ.Γhat_proj k hk)
  choose s hsU hsΓ using hsel
  have hsub : ∀ k, k < M.N → ∃ G ⊆ σ.Γhat k, MeasurableSet G ∧ σ.isiMarg π p k G = 1 := by
    intro k hk
    obtain ⟨G, hGsub, hGm, hGeq⟩ :=
      (σ.Γhat_null k hk (σ.isiMarg π p k) (hL k)).exists_measurable_subset_ae_eq
    refine ⟨G, hGsub, hGm, ?_⟩
    have hae : ∀ᵐ x ∂(σ.isiMarg π p k), x ∈ G := by
      filter_upwards [σ.isiMarg_ae_Γ π hπ p k hk, hGeq.mem_iff] with x hx hx2 using hx2.2 hx
    rw [← prob_compl_eq_zero_iff hGm]
    exact ae_iff.1 hae
  choose G hGsub hGm hG1 using hsub
  set L := σ.isiMarg π p with hLdef
  let E : ∀ k, k < M.N → Set (Y k) := fun k hk =>
    {y | (L k).condKernel y (Prod.mk y ⁻¹' G k hk) < 1}
  have hEm : ∀ k (hk : k < M.N), MeasurableSet (E k hk) := fun k hk =>
    measurableSet_lt (Kernel.measurable_kernel_prodMk_left (hGm k hk)) measurable_const
  have hE0 : ∀ k (hk : k < M.N), ∀ᵐ y ∂(L k).fst, y ∉ E k hk := by
    intro k hk
    have h1 : ∫⁻ y, (L k).condKernel y (Prod.mk y ⁻¹' G k hk) ∂(L k).fst = 1 := by
      rw [← Measure.compProd_apply (hGm k hk), Measure.disintegrate]
      exact hG1 k hk
    have := ae_one_of_lintegral (L k).fst (Kernel.measurable_kernel_prodMk_left (hGm k hk))
      (fun y => prob_le_one) h1
    filter_upwards [this] with y hy
    simp [E, hy]
  let pd : C → ProbabilityMeasure C := fun c => ⟨Measure.dirac c, inferInstance⟩
  let pk : (k : ℕ) → Y k → ProbabilityMeasure C := fun k y => ⟨(L k).condKernel y, inferInstance⟩
  let μh : (k : ℕ) → Y k → ProbabilityMeasure C := fun k y =>
    if hk : k < M.N then (if y ∈ E k hk then pd (s k hk y) else pk k y) else pk k y
  have hmeasK : ∀ k, Measurable (pk k) := fun k => (Kernel.measurable _).subtype_mk
  have hmeasD : Measurable pd := Measure.measurable_dirac.subtype_mk
  have hUM : ∀ k, UnivMeasurable (μh k) := by
    intro k ν hν
    by_cases hk : k < M.N
    · have e : μh k = (E k hk).piecewise (fun y => pd (s k hk y)) (pk k) := by
        funext y; simp only [μh, hk, dite_true, Set.piecewise]
      rw [e]
      intro B hB
      rw [Set.piecewise_preimage, Set.ite]
      exact ((hmeasD.comp_nullMeasurable (hsU k hk ν hν) hB).inter (hEm k hk).nullMeasurableSet).union
        (((hmeasK k).nullMeasurable hB).diff (hEm k hk).nullMeasurableSet)
    · have e : μh k = pk k := by
        funext y; simp only [μh, hk, dite_false]
      rw [e]; exact (hmeasK k).nullMeasurable
  have hMP : σ.IsMarkovPolicy μh := by
    refine ⟨hUM, fun k hk y => ?_⟩
    simp only [μh, hk, dite_true]
    split_ifs with hy
    · exact Measure.dirac_apply_of_mem (hsΓ k hk y)
    · simp only [E, mem_setOf_eq, not_lt] at hy
      exact le_antisymm prob_le_one (hy.trans (measure_mono fun u hu => hGsub k hk hu))
  have hae : ∀ k (hk : k < M.N), ∀ᵐ y ∂(L k).fst, (μh k y : Measure C) = (L k).condKernel y := by
    intro k hk
    filter_upwards [hE0 k hk] with y hy
    simp [μh, pk, hk, hy]
  have hmarg : ∀ k ≤ M.N - 1, L k = σ.psiMarg (markovToPolicy μh) (σ.phi p) k := by
    have hμ' := σ.markov_isPolicy μh hMP
    refine marg_unique σ.that (fun k y => (μh k y : Measure C)) (fun k => umKer_of_univ (hUM k))
      (fun k y => inferInstance) _ _ (M.N - 1) (fun k _ => hL k) ?_ ?_ ?_ ?_ ?_
    · rw [σ.isiMarg_zero_fst _ hπ, σ.psiMarg_zero_fst _ hμ']
    · intro k hk; exact σ.isiMarg_succ_fst _ hπ p k (by omega)
    · intro k hk; exact σ.psiMarg_succ_fst _ hμ' _ k hk
    · intro k hk κ hκm hκ
      have hk' : k < M.N := by have := M.N_pos; omega
      conv_lhs => rw [← Measure.disintegrate (L k) ((L k).condKernel)]
      refine Measure.compProd_congr ?_
      filter_upwards [hκ, hae k hk'] with y h1 h2
      rw [h1, h2]
    · intro k hk κ hκm hκ; exact σ.psiMarg_markov μh hMP _ k hk κ hκ
  refine ⟨μh, hMP, ?_⟩
  have hfin := σ.hfin_of hF _ hπ p
  have hfin' : (∀ k < M.N, ∫⁻ x, negPart (σ.ghat k x)
        ∂(σ.psiMarg (markovToPolicy μh) (σ.phi p) k) ≠ ⊤) ∨
      (∀ k < M.N, ∫⁻ x, posPart (σ.ghat k x)
        ∂(σ.psiMarg (markovToPolicy μh) (σ.phi p) k) ≠ ⊤) := by
    rcases hfin with h | h
    · exact Or.inl fun k hk => (hmarg k (by omega)) ▸ h k hk
    · exact Or.inr fun k hk => (hmarg k (by omega)) ▸ h k hk
  rw [σ.cost_eq_bsum _ hπ p hF, σ.int_costHat _ (σ.markov_isPolicy μh hMP) (σ.phi p) hfin']
  congr 1
  refine List.ofFn_inj.2 (funext fun k => ?_)
  have := hmarg k (by omega)
  rw [hLdef] at this
  rw [this]

end SuffStat

end BertsekasShreve.ImperfectInfo


open MeasureTheory ProbabilityTheory
open BertsekasShreve.ImperfectInfo

theorem solution {S C Z : Type}
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (M : ISIModel S C Z) {Y : ℕ → Type} [∀ k, TopologicalSpace (Y k)] [∀ k, MeasurableSpace (Y k)]
    (σ : SuffStat M Y)
    (hF : (M.Fplus ∧ σ.FhatPlus) ∨ (M.Fminus ∧ σ.FhatMinus))
    (p : ProbabilityMeasure S)
    (π : (k : ℕ) → ProbabilityMeasure S × Info Z C k → ProbabilityMeasure C)
    (hπ : M.IsPolicy π) :
    ∃ μ : (k : ℕ) → Y k → ProbabilityMeasure C, σ.IsMarkovPolicy μ ∧
      M.cost π p = extIntegral (σ.phi p) (σ.costHat (markovToPolicy μ)) :=
  σ.lemma_10_2_aux (hF.imp And.left And.left) p π hπ
