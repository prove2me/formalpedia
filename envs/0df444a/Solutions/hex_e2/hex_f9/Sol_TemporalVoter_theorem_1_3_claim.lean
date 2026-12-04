-- Prove2me | solution 1 for TemporalVoter.theorem_1_3_claim
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T11:14:00.386956+00:00
-- url     : https://prove2.me/submissions/82201166-775c-44d1-af05-cd257fb2ca1e

import Definitions.hex_90.hex_b4.Def_TemporalVoter_TwoOpinionBound
import Definitions.hex_ab.hex_a1.Def_TemporalVoter_metaphaseIndex
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Intervals

open MeasureTheory ProbabilityTheory TemporalVoter Preorder Finset
open scoped Classical ENNReal

noncomputable section

set_option maxHeartbeats 1800000

private theorem vertexLaw_map_opinion {V : Type} [Fintype V] (T : TemporalGraph V) {k l : ℕ}
    (t : ℕ) (x : V → Fin k) (v : V) (f : Fin k → Fin l) :
    (vertexLaw T t x v).map f = vertexLaw T t (f ∘ x) v := by
  unfold vertexLaw
  rw [PMF.map_bind]
  congr 1
  funext b
  cases b
  · simp [PMF.pure_map]
  · simp only [if_true]
    split_ifs with h
    · rw [PMF.map_comp]
    · simp [PMF.pure_map]

private theorem stepLaw_map_opinion {V : Type} [Fintype V] (T : TemporalGraph V) {k l : ℕ}
    (t : ℕ) (x : V → Fin k) (f : Fin k → Fin l) :
    (stepLaw T t x).map (fun σ => f ∘ σ) = stepLaw T t (f ∘ x) := by
  change (Measure.pi (fun v => (vertexLaw T t x v).toMeasure)).map (fun σ v => f (σ v)) =
    Measure.pi (fun v => (vertexLaw T t (f ∘ x) v).toMeasure)
  rw [Measure.pi_map_pi (f := fun _ => f) (fun _ => (measurable_of_finite f).aemeasurable)]
  congr 1
  funext v
  rw [PMF.toMeasure_map _ _ (measurable_of_finite f), vertexLaw_map_opinion]

private theorem voterLaw_probability {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ)
    (state : V → Fin k) : IsProbabilityMeasure (voterLaw T k state) := by
  unfold voterLaw
  infer_instance

private theorem voterLaw_condExp_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω (t + 1)) | Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f y ∂stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  have hf : Measurable f := measurable_of_finite _
  have heval : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hf_int : Integrable (fun ω => f (ω (t + 1))) (voterLaw T k state) :=
    (Integrable.of_finite (μ := (voterLaw T k state).map _) (f := f)).comp_measurable heval
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (fun ω => f (ω (t + 1))) hf_int
  change (voterLaw T k state)[fun ω => f (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ heval _ , Kernel.map_traj_succ_self]
    rfl
  have hi := integral_map (μ := ρ) heval.aemeasurable hf.aestronglyMeasurable
  rw [hmap] at hi
  exact hi.symm

private def shiftGraph {V : Type} [Fintype V] (T : TemporalGraph V) (u : ℕ) : TemporalGraph V where
  G s := T.G (u + s)
  d := T.d
  degree_eq s := T.degree_eq (u + s)
  one_le_d := T.one_le_d

private theorem integral_conditioned_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (σ : V → Fin k) (t : ℕ) (g : (V → Fin k) → ℝ) (E : Set (ℕ → V → Fin k))
    (hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] E) :
    (∫ ω, g (ω (t + 1)) ∂(voterLaw T k σ)[|E]) =
      ∫ ω, (∫ y, g y ∂stepLaw T t (ω t)) ∂(voterLaw T k σ)[|E] := by
  let P := voterLaw T k σ
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin k)
  have := voterLaw_probability T k σ
  have hmeas : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hig : Integrable (fun ω => g (ω (t + 1))) P :=
    (Integrable.of_finite (μ := P.map _) (f := g)).comp_measurable hmeas
  simp only [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
  rw [← setIntegral_condExp (F.le t) hig hE]
  exact congrArg (fun z : ℝ => ((P E)⁻¹).toReal * z)
    (integral_congr_ae (ae_restrict_of_ae (voterLaw_condExp_step T σ t g)))

private theorem integral_unconditioned_step {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (σ : V → Fin k) (t : ℕ) (g : (V → Fin k) → ℝ) :
    (∫ ω, g (ω (t + 1)) ∂voterLaw T k σ) =
      ∫ ω, (∫ y, g y ∂stepLaw T t (ω t)) ∂voterLaw T k σ := by
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin k)
  have := voterLaw_probability T k σ
  rw [← integral_condExp (F.le t)]
  exact integral_congr_ae (voterLaw_condExp_step T σ t g)

private theorem history_measurable {V : Type} [Fintype V] {k : ℕ} (u : ℕ) (h : ℕ → V → Fin k) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => V → Fin k) u] (historyEvent u h) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine ⟨{frestrictLe u h}, MeasurableSet.singleton _, ?_⟩
  ext ω
  change frestrictLe u ω = frestrictLe u h ↔ ∀ s ≤ u, ω s = h s
  constructor
  · exact fun he s hs => congrFun he (⟨s, Finset.mem_Iic.mpr hs⟩ : ↥(Finset.Iic u))
  · intro he
    funext i
    exact he i (Finset.mem_Iic.mp i.2)

private theorem initial_path {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ} (σ : V → Fin k) :
    ∀ᵐ ω ∂voterLaw T k σ, ω 0 = σ := by
  let P := voterLaw T k σ
  let u : ↥(Finset.Iic (0 : ℕ)) → V → Fin k := fun _ => σ
  have hmap : P.map (frestrictLe 0) = Measure.dirac u := by
    change (Kernel.traj (X := fun _ => V → Fin k) (stepKernel T k) 0 u).map (frestrictLe 0) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have he : ∀ᵐ ω ∂P, frestrictLe 0 ω = u := by
    apply (ae_map_iff (measurable_frestrictLe 0).aemeasurable (MeasurableSet.singleton _)).1
    rw [hmap, ae_dirac_eq]
    rfl
  exact he.mono fun ω hω => congrFun hω (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : ↥(Finset.Iic (0 : ℕ)))

private theorem projected_restart_integral {V : Type} [Fintype V] (T : TemporalGraph V)
    {k l : ℕ} (σ : V → Fin k) (u : ℕ) (h : ℕ → V → Fin k)
    (hpos : 0 < voterLaw T k σ (historyEvent u h)) (f : Fin k → Fin l)
    (n : ℕ) (g : (V → Fin l) → ℝ) :
    (∫ ω, g (f ∘ ω (u + n)) ∂(voterLaw T k σ)[|historyEvent u h]) =
      ∫ ω, g (ω n) ∂voterLaw (shiftGraph T u) l (f ∘ h u) := by
  let P := voterLaw T k σ
  let E := historyEvent u h
  let ν := P[|E]
  let σ' := f ∘ h u
  let Q := voterLaw (shiftGraph T u) l σ'
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin k)
  have : IsProbabilityMeasure P := voterLaw_probability T k σ
  have : IsProbabilityMeasure Q := voterLaw_probability (shiftGraph T u) l σ'
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos.ne'
  have hE : MeasurableSet[F u] E := history_measurable u h
  change (∫ ω, g (f ∘ ω (u + n)) ∂ν) = ∫ ω, g (ω n) ∂Q
  induction n generalizing g with
  | zero =>
    rw [Nat.add_zero]
    have he : ∀ᵐ ω ∂ν, ω u = h u := Measure.ae_smul_measure
      ((ae_restrict_mem (μ := P) (F.le u E hE)).mono fun _ hw => hw u le_rfl) (P E)⁻¹
    have hl := he.mono fun _ hw => congrArg (fun x => g (f ∘ x)) hw
    have hr := (initial_path (shiftGraph T u) σ').mono fun _ hw => congrArg g hw
    rw [integral_congr_ae hl, integral_congr_ae hr]
    simp [σ']
  | succ n ih =>
    rw [Nat.add_succ]
    have hsE : MeasurableSet[F (u + n)] E := F.mono (Nat.le_add_right u n) E hE
    rw [integral_conditioned_step T σ (u + n) (fun x => g (f ∘ x)) E hsE,
      integral_unconditioned_step (shiftGraph T u) σ' n g]
    have he (ω : ℕ → V → Fin k) :
        (∫ y, g (f ∘ y) ∂stepLaw T (u + n) (ω (u + n))) =
          ∫ z, g z ∂stepLaw (shiftGraph T u) n (f ∘ ω (u + n)) := by
      have hm : Measurable (fun y : V → Fin k => f ∘ y) := measurable_of_finite _
      have hi := integral_map (μ := stepLaw T (u + n) (ω (u + n)))
        hm.aemeasurable (measurable_of_finite g).aestronglyMeasurable
      rw [stepLaw_map_opinion] at hi
      exact hi.symm
    simp_rw [he]
    exact ih (fun x => ∫ y, g y ∂stepLaw (shiftGraph T u) n x)

private theorem voterLaw_condExp_pair {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (state : V → Fin k) (t : ℕ) (f : (V → Fin k) → (V → Fin k) → ℝ) :
    (voterLaw T k state)[fun ω => f (ω t) (ω (t + 1)) |
      Filtration.piLE (X := fun _ : ℕ => V → Fin k) t]
      =ᵐ[voterLaw T k state] fun ω => ∫ y, f (ω t) y ∂stepLaw T t (ω t) := by
  have := voterLaw_probability T k state
  let eval (ω : ℕ → V → Fin k) := (ω t, ω (t + 1))
  have heval : Measurable eval := (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hi : Integrable f.uncurry ((voterLaw T k state).map eval) := Integrable.of_finite
  have hce := @Kernel.condExp_traj (fun _ => V → Fin k) (fun _ => inferInstance)
    (stepKernel T k) (fun _ => inferInstance) ℝ inferInstance inferInstance inferInstance
    0 t (Nat.zero_le t) (fun _ => state) (f.uncurry ∘ eval) (hi.comp_measurable heval)
  change (voterLaw T k state)[fun ω => f (ω t) (ω (t + 1)) |
    Filtration.piLE (X := fun _ : ℕ => V → Fin k) t] =ᵐ[voterLaw T k state] _ at hce
  refine hce.trans (ae_of_all _ fun ω => ?_)
  let ρ := Kernel.traj (stepKernel T k) t (frestrictLe t ω)
  have hprefixMap : ρ.map (frestrictLe t) = Measure.dirac (frestrictLe t ω) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (frestrictLe t) = _
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have hprefix : ∀ᵐ y ∂ρ, frestrictLe t y = frestrictLe t ω := by
    apply (ae_map_iff (measurable_frestrictLe t).aemeasurable (MeasurableSet.singleton _)).1
    rw [hprefixMap, ae_dirac_eq]
    rfl
  have hcurr : ∀ᵐ y ∂ρ, y t = ω t := hprefix.mono fun y hy =>
    congrFun hy (⟨t, Finset.mem_Iic.2 le_rfl⟩ : ↥(Finset.Iic t))
  have hnext : Measurable (fun ω : ℕ → V → Fin k => ω (t + 1)) := measurable_pi_apply _
  have hmap : ρ.map (fun ω => ω (t + 1)) = stepLaw T t (ω t) := by
    change (Kernel.traj (stepKernel T k) t (frestrictLe t ω)).map (fun ω => ω (t + 1)) = _
    rw [← Kernel.map_apply _ hnext _, Kernel.map_traj_succ_self]
    rfl
  have hm : Measurable (f (ω t)) := measurable_of_finite _
  have hmapIntegral := integral_map (μ := ρ) hnext.aemeasurable hm.aestronglyMeasurable
  rw [hmap] at hmapIntegral
  exact (integral_congr_ae (hcurr.mono fun y hy => by
    change f (y t) (y (t + 1)) = f (ω t) (y (t + 1))
    rw [hy])).trans hmapIntegral.symm

private theorem support_vertexLaw {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (t : ℕ) (x : V → Fin k) (v : V) : (vertexLaw T t x v).support ⊆ Set.range x := by
  intro q hq
  unfold vertexLaw at hq
  obtain ⟨b, _, hq⟩ := (PMF.mem_support_bind_iff _ _ q).mp hq
  split_ifs at hq
  · rw [PMF.mem_support_map_iff] at hq
    obtain ⟨w, _, hw⟩ := hq
    exact ⟨w, hw⟩
  · rw [PMF.mem_support_pure_iff] at hq
    exact ⟨v, hq.symm⟩
  · rw [PMF.mem_support_pure_iff] at hq
    exact ⟨v, hq.symm⟩

private theorem stepLaw_no_new_opinions {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (t : ℕ) (x : V → Fin k) : ∀ᵐ y ∂stepLaw T t x, opinionsPresent y ⊆ opinionsPresent x := by
  have h (v : V) : ∀ᵐ y ∂stepLaw T t x, y v ∈ Set.range x := by
    have hmp := measurePreserving_eval (μ := fun v => (vertexLaw T t x v).toMeasure) v
    change MeasurePreserving (Function.eval v) (stepLaw T t x) (vertexLaw T t x v).toMeasure at hmp
    refine hmp.quasiMeasurePreserving.ae ?_
    have hp : ∀ᵐ q ∂(vertexLaw T t x v).toMeasure, q ∈ (vertexLaw T t x v).support := by
      rw [← PMF.restrict_toMeasure_support]
      exact ae_restrict_mem (PMF.support_countable _).measurableSet
    exact hp.mono fun _ hq => support_vertexLaw T t x v hq
  filter_upwards [ae_all_iff.2 h] with y hy
  intro q hq
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨w, hw⟩ := hy v
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩

private theorem path_opinions_antitone {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (σ : V → Fin k) : ∀ᵐ ω ∂voterLaw T k σ, Antitone (fun t => opinionsPresent (ω t)) := by
  let P := voterLaw T k σ
  let F := Filtration.piLE (X := fun _ : ℕ => V → Fin k)
  have := voterLaw_probability T k σ
  have hstep (t : ℕ) : ∀ᵐ ω ∂P, opinionsPresent (ω (t + 1)) ⊆ opinionsPresent (ω t) := by
    let Bad : Set (ℕ → V → Fin k) := {ω | ¬ (opinionsPresent (ω (t + 1)) ⊆ opinionsPresent (ω t))}
    let badWeight (x y : V → Fin k) : ℝ := if opinionsPresent y ⊆ opinionsPresent x then 0 else 1
    let eval (ω : ℕ → V → Fin k) := (ω t, ω (t + 1))
    have hev : Measurable eval := (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hBad : MeasurableSet Bad := hev (MeasurableSet.of_discrete (s := {p : (V → Fin k) × (V → Fin k) |
      ¬ (opinionsPresent p.2 ⊆ opinionsPresent p.1)}))
    have hs (x : V → Fin k) : (∫ y, badWeight x y ∂stepLaw T t x) = 0 := by
      have he : badWeight x =ᵐ[stepLaw T t x] fun _ => 0 :=
        (stepLaw_no_new_opinions T t x).mono fun _ hb => if_pos hb
      rw [integral_congr_ae he, integral_zero]
    have hzero : (∫ ω, badWeight (ω t) (ω (t + 1)) ∂P) = 0 := by
      rw [← integral_condExp (F.le t)]
      rw [integral_congr_ae (voterLaw_condExp_pair T σ t badWeight)]
      simp_rw [hs, integral_zero]
    have hBad' (ω : ℕ → V → Fin k) : badWeight (ω t) (ω (t + 1)) =
        Bad.indicator (1 : (ℕ → V → Fin k) → ℝ) ω := by
      by_cases hw : opinionsPresent (ω (t + 1)) ⊆ opinionsPresent (ω t)
      · rw [Set.indicator_of_notMem (s := Bad) (not_not_intro hw)]
        exact if_pos hw
      · rw [Set.indicator_of_mem (s := Bad) hw]
        exact if_neg hw
    simp_rw [hBad'] at hzero
    rw [integral_indicator_one hBad, measureReal_def] at hzero
    rw [ENNReal.toReal_eq_zero_iff] at hzero
    exact ae_iff.2 (hzero.resolve_right (measure_ne_top P Bad))
  exact (ae_all_iff.2 hstep).mono fun ω hω => antitone_nat_of_succ_le hω

private def prefixSum (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, a i

private theorem prefix_mono (φ : ℕ → ℝ) (hφ : ∀ i, 0 ≤ φ i) : Monotone (prefixSum φ) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun i _ _ => hφ i)

private theorem phaseIndex_prefix_ge (φ : ℕ → ℝ) {r : ℕ} (h : ∃ ℓ, (r : ℝ) ≤ prefixSum φ ℓ) :
    (r : ℝ) ≤ prefixSum φ (phaseIndex φ r) := Nat.sInf_mem h

private theorem phaseIndex_min (φ : ℕ → ℝ) {r ℓ : ℕ} (h : (r : ℝ) ≤ prefixSum φ ℓ) :
    phaseIndex φ r ≤ ℓ := Nat.sInf_le h

private theorem phaseIndex_mono_of_reach (φ : ℕ → ℝ) {r s : ℕ} (hrs : r ≤ s)
    (hs : ∃ ℓ, (s : ℝ) ≤ prefixSum φ ℓ) : phaseIndex φ r ≤ phaseIndex φ s :=
  phaseIndex_min φ ((by exact_mod_cast hrs : (r : ℝ) ≤ s).trans (phaseIndex_prefix_ge φ hs))

private theorem phaseStart_mono_of_reach (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {r s : ℕ} (hrs : r ≤ s)
    (hs : ∃ ℓ, (s : ℝ) ≤ prefixSum φ ℓ) : phaseStart Δ φ r ≤ phaseStart Δ φ s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (phaseIndex_mono_of_reach φ hrs hs))
    (fun _ _ _ => Nat.zero_le _)

private theorem phaseIndex_zero (φ : ℕ → ℝ) : phaseIndex φ 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact phaseIndex_min φ (by simp [prefixSum])

private theorem phaseStart_zero (Δ : ℕ → ℕ) (φ : ℕ → ℝ) : phaseStart Δ φ 0 = 0 := by
  simp [phaseStart, Iminus, phaseIndex_zero]

private theorem phaseIndex_overshoot (φ : ℕ → ℝ) (hφ : ∀ i, φ i ≤ 1) (r : ℕ) :
    prefixSum φ (phaseIndex φ r) ≤ (r : ℝ) + 1 := by
  cases hidx : phaseIndex φ r with
  | zero => simp [prefixSum]; positivity
  | succ t =>
    have hp : prefixSum φ t < (r : ℝ) := by
      by_contra! h
      have := phaseIndex_min φ h
      omega
    unfold prefixSum at hp ⊢
    rw [Finset.sum_range_succ]
    linarith [hφ t]

private theorem phase_budget (φ : ℕ → ℝ) (hφ : ∀ i, φ i ≤ 1) {r s : ℕ} (hrs : r ≤ s)
    (hs : ∃ ℓ, (s : ℝ) ≤ prefixSum φ ℓ) :
    (s : ℝ) - r - 1 ≤ ∑ j ∈ Finset.range (phaseIndex φ s - phaseIndex φ r), φ (phaseIndex φ r + j) := by
  let a := phaseIndex φ r
  let b := phaseIndex φ s
  have hab : a ≤ b := phaseIndex_mono_of_reach φ hrs hs
  have hb : a + (b - a) = b := by omega
  have hsplit := Finset.sum_range_add φ a (b - a)
  rw [hb] at hsplit
  have hstart := phaseIndex_overshoot φ hφ r
  have hend := phaseIndex_prefix_ge φ hs
  change (s : ℝ) - r - 1 ≤ ∑ j ∈ Finset.range (b - a), φ (a + j)
  dsimp only [prefixSum] at hstart hend
  change (∑ j ∈ Finset.range a, φ j) ≤ (r : ℝ) + 1 at hstart
  change (s : ℝ) ≤ ∑ j ∈ Finset.range b, φ j at hend
  linarith

private theorem metaphase_le_cap {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} (α : ℕ) (ω : ℕ → V → Fin k) :
    metaphaseIndex T B Δ φ α ω ≤ rmax T B := by
  unfold metaphaseIndex
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.find_min' _ (Or.inl rfl)

private theorem metaphase_at_threshold {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} {α r : ℕ} (ω : ℕ → V → Fin k)
    (h : ((opinionsPresent (ω (phaseStart Δ φ r))).card : ℝ) ≤
      max ((5 / 6 : ℝ) ^ α * (opinionsPresent (ω 0)).card) 1) :
    metaphaseIndex T B Δ φ α ω ≤ r := by
  unfold metaphaseIndex
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.find_min' _ (Or.inr h)

private theorem metaphase_first_threshold {V : Type} [Fintype V] (T : TemporalGraph V) (B : ℝ)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) {k : ℕ} {α : ℕ} (ω : ℕ → V → Fin k)
    (hα : α ≠ 0) (hcap : metaphaseIndex T B Δ φ α ω < rmax T B) :
    ((opinionsPresent (ω (phaseStart Δ φ (metaphaseIndex T B Δ φ α ω)))).card : ℝ) ≤
      max ((5 / 6 : ℝ) ^ α * (opinionsPresent (ω 0)).card) 1 := by
  unfold metaphaseIndex at hcap ⊢
  simp only [if_neg hα] at hcap ⊢
  exact (Nat.find_spec (⟨rmax T B, Or.inl rfl⟩ : ∃ r, r = rmax T B ∨
    ((opinionsPresent (ω (phaseStart Δ φ r))).card : ℝ) ≤
      max ((5 / 6 : ℝ) ^ α * (opinionsPresent (ω 0)).card) 1)).resolve_left hcap.ne

private theorem shift_left_boundary (Δ : ℕ → ℕ) (a j : ℕ) :
    Iminus Δ a + Iminus (fun i => Δ (a + i)) j = Iminus Δ (a + j) := by
  unfold Iminus
  rw [Finset.sum_range_add]

private theorem shift_right_boundary (Δ : ℕ → ℕ) (a j : ℕ) (hΔ : 1 ≤ Δ (a + j)) :
    Iminus Δ a + Iplus (fun i => Δ (a + i)) j = Iplus Δ (a + j) := by
  change Iminus Δ a + (Iminus (fun i => Δ (a + i)) j + Δ (a + j) - 1) =
    Iminus Δ (a + j) + Δ (a + j) - 1
  have h := shift_left_boundary Δ a j
  omega

private theorem shifted_interval {V : Type} [Fintype V] (T : TemporalGraph V) (u a b : ℕ) :
    intervalCond (shiftGraph T u) a b = intervalCond T (u + a) (u + b) := by
  let admissible := {s : Finset V // 0 < T.vol s ∧ T.vol s ≤ T.m}
  change (⨅ s : admissible, intervalCondSet (shiftGraph T u) a b s.1) =
    ⨅ s : admissible, intervalCondSet T (u + a) (u + b) s.1
  congr 1
  funext s
  unfold intervalCondSet iSup
  congr 1
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    have ht := Finset.mem_Icc.mp t.2
    exact ⟨⟨u + (t : ℕ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, rfl⟩
  · rintro ⟨t, rfl⟩
    have ht := Finset.mem_Icc.mp t.2
    let j : ↥(Finset.Icc a b) := ⟨(t : ℕ) - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hj : u + (j : ℕ) = t := by dsimp [j]; omega
    refine ⟨j, ?_⟩
    change condAt T (u + (j : ℕ)) s.1 = condAt T t s.1
    rw [hj]

private theorem consensus_iff_card_le_one {V : Type} [Fintype V] {k : ℕ} (x : V → Fin k) :
    IsConsensus x ↔ (opinionsPresent x).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  constructor
  · intro hx q r hq hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hr
    exact hx v w
  · intro hx v w
    exact hx (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)

private theorem larger_time_consensus {V : Type} [Fintype V] {k : ℕ} (ω : ℕ → V → Fin k)
    (hω : Antitone (fun t => opinionsPresent (ω t))) {s t : ℕ} (hst : s ≤ t)
    (hs : IsConsensus (ω s)) : IsConsensus (ω t) :=
  (consensus_iff_card_le_one (ω t)).2
    ((Finset.card_le_card (hω hst)).trans ((consensus_iff_card_le_one (ω s)).1 hs))

private theorem restarted_failure_expectation (b : ℝ) (hb : TwoOpinionBound b)
    {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ} (σ : V → Fin k)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) (hΔ : ∀ i, 1 ≤ Δ i) (hφ : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1)
    (hcond : ∀ i, φ i ≤ intervalCond T (Iminus Δ i) (Iplus Δ i)) (a n : ℕ) (hn : 0 < n)
    (h : ℕ → V → Fin k) (f : Fin k → Fin 2)
    (hpos : 0 < voterLaw T k σ (historyEvent (Iminus Δ a) h))
    (hpay : b * (T.vol (minoritySet T (f ∘ h (Iminus Δ a))) / T.dmin +
          Real.log (1 + T.vol (minoritySet T (f ∘ h (Iminus Δ a))))) ≤ ∑ j ∈ Finset.range n, φ (a + j)) :
    ∫ ω, (if IsConsensus (f ∘ ω (Iminus Δ (a + n))) then 0 else 1 : ℝ)
      ∂(voterLaw T k σ)[|historyEvent (Iminus Δ a) h] ≤ 1 / 2 := by
  let u := Iminus Δ a
  let T' := shiftGraph T u
  let Δ' (i : ℕ) := Δ (a + i)
  let φ' (i : ℕ) := φ (a + i)
  let σ' := f ∘ h u
  let H := Iminus Δ' n
  let Q := voterLaw T' 2 σ'
  have : IsProbabilityMeasure Q := voterLaw_probability T' 2 σ'
  have hQcond (i : ℕ) : φ' i ≤ intervalCond T' (Iminus Δ' i) (Iplus Δ' i) := by
    change φ (a + i) ≤ intervalCond (shiftGraph T (Iminus Δ a)) (Iminus Δ' i) (Iplus Δ' i)
    rw [shifted_interval, shift_left_boundary, shift_right_boundary Δ a i (hΔ _)]
    exact hcond _
  have hJ : ∃ j, b * (T'.vol (minoritySet T' σ') / T'.dmin +
      Real.log (1 + T'.vol (minoritySet T' σ'))) ≤ ∑ i ∈ Finset.range (j + 1), φ' i := by
    refine ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hn]
    exact hpay
  have hidx : Nat.find hJ + 1 ≤ n := by
    have hw : b * (T'.vol (minoritySet T' σ') / T'.dmin +
        Real.log (1 + T'.vol (minoritySet T' σ'))) ≤ ∑ i ∈ Finset.range ((n - 1) + 1), φ' i := by
      rw [Nat.sub_add_cancel hn]
      exact hpay
    have := Nat.find_min' hJ hw
    omega
  let Success : Set (ℕ → V → Fin 2) := {ω | IsConsensus (ω H)}
  let g (y : V → Fin 2) : ℝ := if IsConsensus y then 0 else 1
  have hS : MeasurableSet Success := measurable_pi_apply (X := fun _ : ℕ => V → Fin 2) H
    (MeasurableSet.of_discrete (s := {y : V → Fin 2 | IsConsensus y}))
  have hbudget := hb V T' σ' Δ' φ' (fun i => hΔ _) (fun i => hφ _) hQcond hJ
  have htime : ∑ i ∈ Finset.range (Nat.find hJ + 1), Δ' i ≤ H :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hidx) (fun _ _ _ => Nat.zero_le _)
  have hsucc : (1 / 2 : ℝ≥0∞) ≤ Q Success := by
    refine hbudget.trans (measure_mono_ae ?_)
    exact (path_opinions_antitone T' σ').mono fun ω hω ⟨t, ht, hc⟩ =>
      larger_time_consensus ω hω (ht.trans htime) hc
  have hfail : Q Successᶜ ≤ 1 / 2 := by
    rw [prob_compl_eq_one_sub hS]
    exact (tsub_le_tsub_left hsucc 1).trans (by norm_num)
  have hr : (∫ ω, g (ω H) ∂Q) ≤ 1 / 2 := by
    have he (ω : ℕ → V → Fin 2) : g (ω H) = Successᶜ.indicator (1 : (ℕ → V → Fin 2) → ℝ) ω := by
      by_cases hw : IsConsensus (ω H)
      · rw [Set.indicator_of_notMem (s := Successᶜ) (not_not_intro hw)]
        exact if_pos hw
      · rw [Set.indicator_of_mem (s := Successᶜ) hw]
        exact if_neg hw
    rw [integral_congr_ae (ae_of_all _ he)]
    rw [integral_indicator_one hS.compl, measureReal_def]
    have hk := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) hfail
    simpa [ENNReal.toReal_div] using hk
  have he := projected_restart_integral T σ u h hpos f H g
  change (∫ ω, g (f ∘ ω (Iminus Δ (a + n))) ∂(voterLaw T k σ)[|historyEvent u h]) ≤ 1 / 2
  rw [← shift_left_boundary Δ a n]
  exact he.le.trans hr

private def isolateOpinion {k : ℕ} (q x : Fin k) : Fin 2 := if x = q then 0 else 1

private def opinionVolume {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (x : V → Fin k) (q : Fin k) : ℝ := T.vol (Finset.univ.filter fun v => x v = q)

private theorem total_opinion_volume {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (x : V → Fin k) : (∑ q ∈ opinionsPresent x, opinionVolume T x q) = 2 * T.m := by
  unfold opinionVolume TemporalGraph.vol TemporalGraph.m
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ v : V, (T.d v : ℝ) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv : x v ∈ opinionsPresent x := Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_eq_single_of_mem (x v) hv (fun q _ hn => if_neg (Ne.symm hn)), if_pos rfl]
    _ = _ := by ring

private theorem minority_projected_le {V : Type} [Fintype V] (T : TemporalGraph V) {k : ℕ}
    (x : V → Fin k) (q : Fin k) : T.vol (minoritySet T (isolateOpinion q ∘ x)) ≤ opinionVolume T x q := by
  have hz : opinionZeroSet (isolateOpinion q ∘ x) = Finset.univ.filter (fun v => x v = q) := by
    ext v
    by_cases h : x v = q <;> simp [opinionZeroSet, isolateOpinion, h]
  rw [← show T.vol (opinionZeroSet (isolateOpinion q ∘ x)) = opinionVolume T x q from congrArg T.vol hz]
  unfold minoritySet
  split_ifs with h
  · exact le_rfl
  · exact (lt_of_not_ge h).le

private theorem isolated_not_consensus {V : Type} [Fintype V] {k : ℕ} (x : V → Fin k) (q : Fin k)
    (hq : q ∈ opinionsPresent x) (hno : ¬IsConsensus x) : ¬IsConsensus (isolateOpinion q ∘ x) := by
  intro hc
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hq
  have hq' (w : V) : x w = q := by
    by_contra hw
    have he := hc w v
    simp [isolateOpinion, hw, hv] at he
  exact hno fun v w => (hq' v).trans (hq' w).symm

theorem solution (b : ℝ) (hb_pos : 0 < b) (hb : TwoOpinionBound b) (B : ℝ) (_hB : 0 < B)
    {V : Type} [Fintype V] (T : TemporalGraph V) (k : ℕ) (σ₀ : V → Fin k)
    (Δ : ℕ → ℕ) (φ : ℕ → ℝ) (hΔ : ∀ j, 1 ≤ Δ j) (hφ : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1)
    (hcond : ∀ j, φ j ≤ intervalCond T (Iminus Δ j) (Iplus Δ j))
    (hphases : ∃ ℓ, (rmax T B : ℝ) ≤ ∑ j ∈ Finset.range ℓ, φ j)
    (r α : ℕ) (h : ℕ → V → Fin k)
    (hpos : 0 < voterLaw T k σ₀ (historyEvent (phaseStart Δ φ r) h))
    (hdet : ∀ ω ∈ historyEvent (phaseStart Δ φ r) h,
      metaphaseIndex T B Δ φ α ω ≤ r ∧ r < metaphaseIndex T B Δ φ (α + 1) ω) :
    (voterLaw T k σ₀)[|historyEvent (phaseStart Δ φ r) h]
        {ω | r + (1 + ⌈b * (6 * T.m /
            (T.dmin * ((opinionsPresent (h (phaseStart Δ φ (metaphaseIndex T B Δ φ α h)))).card : ℝ))
            + Real.log (1 + 6 * T.m /
              ((opinionsPresent (h (phaseStart Δ φ (metaphaseIndex T B Δ φ α h)))).card : ℝ)))⌉₊)
          < metaphaseIndex T B Δ φ (α + 1) ω} ≤ 2 / 3 := by
  let P := voterLaw T k σ₀
  let u := phaseStart Δ φ r
  let E := historyEvent u h
  let ν := P[|E]
  let old := metaphaseIndex T B Δ φ α h
  let N := (opinionsPresent (h (phaseStart Δ φ old))).card
  let limit : ℝ := 6 * T.m / N
  let cost := b * (6 * T.m / (T.dmin * (N : ℝ)) + Real.log (1 + limit))
  let s := r + (1 + ⌈cost⌉₊)
  let C := opinionsPresent (h u)
  let Δₛ := phaseStart Δ φ s
  let next (ω : ℕ → V → Fin k) := metaphaseIndex T B Δ φ (α + 1) ω
  change ν {ω | s < next ω} ≤ 2 / 3
  by_cases hcap : rmax T B ≤ s
  · have he : {ω | s < next ω} = ∅ := by
      ext ω
      exact ⟨fun hw => (not_lt_of_ge ((metaphase_le_cap T B Δ φ (α + 1) ω).trans hcap)) hw,
        False.elim⟩
    rw [he, measure_empty]
    positivity
  have hs_cap : s < rmax T B := lt_of_not_ge hcap
  have hrs : r ≤ s := by dsimp [s]; omega
  have hreach (i : ℕ) (hi : i ≤ rmax T B) : ∃ ℓ, (i : ℝ) ≤ prefixSum φ ℓ := by
    obtain ⟨ℓ, hℓ⟩ := hphases
    exact ⟨ℓ, (by exact_mod_cast hi : (i : ℝ) ≤ rmax T B).trans hℓ⟩
  have hs_reach := hreach s hs_cap.le
  have hr_reach := hreach r (hrs.trans hs_cap.le)
  have hhere : h ∈ E := fun _ _ => rfl
  have hold := (hdet h hhere).1
  have hnext := (hdet h hhere).2
  have hclock_old : phaseStart Δ φ old ≤ u := phaseStart_mono_of_reach Δ φ hold hr_reach
  have hclock_future : u ≤ Δₛ := phaseStart_mono_of_reach Δ φ hrs hs_reach
  have hnot_hit : max ((5 / 6 : ℝ) ^ (α + 1) * (opinionsPresent (h 0)).card) 1 < (C.card : ℝ) := by
    by_contra! hle
    exact (not_le_of_gt hnext) (metaphase_at_threshold T B Δ φ h hle)
  have hCpos : (1 : ℝ) < C.card := (le_max_right _ _).trans_lt hnot_hit
  have : IsProbabilityMeasure P := voterLaw_probability T k σ₀
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos.ne'
  have hE : MeasurableSet E := (Filtration.piLE (X := fun _ : ℕ => V → Fin k)).le u E (history_measurable u h)
  have hνE : ∀ᵐ ω ∂ν, ω ∈ E := Measure.ae_smul_measure (ae_restrict_mem (μ := P) hE) (P E)⁻¹
  have hνmono : ∀ᵐ ω ∂ν, Antitone (fun t => opinionsPresent (ω t)) :=
    Measure.ae_smul_measure (ae_restrict_of_ae (path_opinions_antitone T σ₀)) (P E)⁻¹
  have hCN : C.card ≤ N := by
    have he : ∀ᵐ ω ∂ν, C.card ≤ N := (hνE.and hνmono).mono fun ω ⟨hw, hm⟩ => by
      have hh := Finset.card_le_card (hm hclock_old)
      change (opinionsPresent (ω u)).card ≤ (opinionsPresent (ω (phaseStart Δ φ old))).card at hh
      rw [hw u le_rfl, hw _ hclock_old] at hh
      exact hh
    exact he.exists.choose_spec
  have hNr : (0 : ℝ) < N := by
    have : (C.card : ℝ) ≤ N := by exact_mod_cast hCN
    linarith
  have hNupper : (N : ℝ) ≤ (5 / 6 : ℝ) ^ α * (opinionsPresent (h 0)).card := by
    by_cases hα : α = 0
    · have hzero : old = 0 := by simp [old, hα, metaphaseIndex]
      simp [N, hzero, phaseStart_zero, hα]
    · have hthreshold := metaphase_first_threshold T B Δ φ h hα (hold.trans_lt (hrs.trans_lt hs_cap))
      have hNr1 : (1 : ℝ) < N := hCpos.trans_le (by exact_mod_cast hCN)
      exact (le_max_iff.mp hthreshold).resolve_right (not_le_of_gt hNr1)
  have hV : Nonempty V := by
    have hc : 0 < C.card := by exact_mod_cast (show (0 : ℝ) < C.card by linarith)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hc
    obtain ⟨v, _, _⟩ := Finset.mem_image.mp hq
    exact ⟨v⟩
  have hm : 0 < T.m := by
    obtain ⟨v⟩ := hV
    have hv : (0 : ℝ) < T.d v := by exact_mod_cast T.one_le_d v
    have hsum : (T.d v : ℝ) ≤ ∑ w : V, (T.d w : ℝ) :=
      Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ _)
    unfold TemporalGraph.m
    linarith
  have hd : 0 < T.dmin := by
    have hd' : (1 : ℝ) ≤ T.dmin := le_ciInf fun v => by exact_mod_cast T.one_le_d v
    linarith
  have hlimit : 0 < limit := by dsimp [limit]; positivity
  have hlimitcost : cost = b * (limit / T.dmin + Real.log (1 + limit)) := by dsimp [cost, limit]; ring
  have hcost : 0 < cost := by
    rw [hlimitcost]
    exact mul_pos hb_pos (add_pos_of_pos_of_nonneg (div_pos hlimit hd) (Real.log_nonneg (by linarith)))
  let a := phaseIndex φ r
  let n := phaseIndex φ s - a
  have hap : a ≤ phaseIndex φ s := phaseIndex_mono_of_reach φ hrs hs_reach
  have ha_n : a + n = phaseIndex φ s := by dsimp [n]; omega
  have hpay : cost ≤ ∑ j ∈ Finset.range n, φ (a + j) := by
    have hbudget := phase_budget φ (fun i => (hφ i).2) hrs hs_reach
    have hcast : (s : ℝ) - r - 1 = (⌈cost⌉₊ : ℝ) := by dsimp [s]; push_cast; ring
    rw [hcast] at hbudget
    exact (Nat.le_ceil _).trans hbudget
  have hn : 0 < n := by
    by_contra! h
    have hn' : n = 0 := Nat.eq_zero_of_le_zero h
    simp [hn'] at hpay
    exact (not_le_of_gt hcost) hpay
  let mass := opinionVolume T (h u)
  let small := C.filter fun q => mass q ≤ limit
  let large := C.filter fun q => ¬mass q ≤ limit
  have hlarge_sum : ((large.card : ℝ) * limit) ≤ 2 * T.m := by
    calc
      _ = ∑ _q ∈ large, limit := by simp [nsmul_eq_mul]
      _ ≤ ∑ q ∈ large, mass q := Finset.sum_le_sum fun q hq =>
        (lt_of_not_ge (Finset.mem_filter.mp hq).2).le
      _ ≤ ∑ q ∈ C, mass q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      _ = _ := total_opinion_volume T (h u)
  have hlarge : (large.card : ℝ) ≤ N / 3 := by
    dsimp only [limit] at hlarge_sum
    rw [← mul_div_assoc] at hlarge_sum
    have he := (div_le_iff₀ hNr).mp hlarge_sum
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).2
    apply le_of_mul_le_mul_right _ hm
    nlinarith only [he]
  let X (q : Fin k) (ω : ℕ → V → Fin k) : ℝ :=
    if IsConsensus (isolateOpinion q ∘ ω Δₛ) then 0 else 1
  have hX (q : Fin k) (hq : q ∈ small) : (∫ ω, X q ω ∂ν) ≤ 1 / 2 := by
    have hmass : mass q ≤ limit := (Finset.mem_filter.mp hq).2
    let v := T.vol (minoritySet T (isolateOpinion q ∘ h u))
    have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hv_le : v ≤ limit := (minority_projected_le T (h u) q).trans hmass
    have hlog : Real.log (1 + v) ≤ Real.log (1 + limit) :=
      Real.log_le_log (by linarith) (by linarith)
    have hbudget : b * (v / T.dmin + Real.log (1 + v)) ≤ ∑ j ∈ Finset.range n, φ (a + j) := by
      refine (le_trans ?_ hpay)
      rw [hlimitcost]
      exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hv_le hd.le) hlog) hb_pos.le
    have hs' := restarted_failure_expectation b hb T σ₀ Δ φ hΔ hφ hcond a n hn h
      (isolateOpinion q) hpos hbudget
    change (∫ ω, (if IsConsensus (isolateOpinion q ∘ ω (Iminus Δ (a + n))) then 0 else 1 : ℝ) ∂ν) ≤ 1 / 2 at hs'
    rw [ha_n] at hs'
    exact hs'
  let Bad : Set (ℕ → V → Fin k) := {ω | ¬IsConsensus (ω Δₛ) ∧
    (5 / 6 : ℝ) * N < (opinionsPresent (ω Δₛ)).card}
  have hBad : MeasurableSet Bad := measurable_pi_apply (X := fun _ : ℕ => V → Fin k) Δₛ (MeasurableSet.of_discrete
    (s := {y : V → Fin k | ¬IsConsensus y ∧ (5 / 6 : ℝ) * N < (opinionsPresent y).card}))
  have hfail_le : ν {ω | s < next ω} ≤ ν Bad := by
    refine measure_mono_ae (hνE.mono fun ω hw hfail => ?_)
    have hbig : max ((5 / 6 : ℝ) ^ (α + 1) * (opinionsPresent (ω 0)).card) 1 <
        (opinionsPresent (ω Δₛ)).card := by
      by_contra! hn
      exact not_le_of_gt hfail (metaphase_at_threshold T B Δ φ ω hn)
    rw [hw 0 (Nat.zero_le u)] at hbig
    refine ⟨fun hc => ?_, ?_⟩
    · have hcard := (consensus_iff_card_le_one _).1 hc
      exact (not_le_of_gt ((le_max_right _ _).trans_lt hbig)) (by exact_mod_cast hcard)
    · have hθ : (5 / 6 : ℝ) * N ≤ (5 / 6 : ℝ) ^ (α + 1) * (opinionsPresent (h 0)).card := by
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_left hNupper (by norm_num : (0 : ℝ) ≤ 5 / 6)]
      exact (hθ.trans (le_max_left _ _)).trans_lt hbig
  let D := (5 / 6 : ℝ) * N - large.card
  have hD : 0 < D := by dsimp [D]; linarith
  have hintX (q : Fin k) : Integrable (X q) ν := by
    let F (z : V → Fin k) : ℝ := if IsConsensus (isolateOpinion q ∘ z) then 0 else 1
    have hm : Measurable (fun ω : ℕ → V → Fin k => ω Δₛ) := measurable_pi_apply _
    exact (Integrable.of_finite (μ := ν.map _) (f := F)).comp_measurable hm
  have hXnn (q : Fin k) (ω : ℕ → V → Fin k) : 0 ≤ X q ω := by
    dsimp only [X]; split_ifs <;> norm_num
  have hpw : ∀ᵐ ω ∂ν, D * Bad.indicator (1 : (ℕ → V → Fin k) → ℝ) ω ≤ ∑ q ∈ small, X q ω := by
    filter_upwards [hνE, hνmono] with ω hw hmon
    by_cases hyes : ω ∈ Bad
    · rw [Set.indicator_of_mem hyes, Pi.one_apply, mul_one]
      have hsub : opinionsPresent (ω Δₛ) ⊆ C := by
        have hs := hmon hclock_future
        change opinionsPresent (ω Δₛ) ⊆ opinionsPresent (ω u) at hs
        rwa [hw _ le_rfl] at hs
      have hcount : ((opinionsPresent (ω Δₛ)).card : ℝ) ≤ ∑ q ∈ C, X q ω := by
        calc
          _ = ∑ q ∈ opinionsPresent (ω Δₛ), X q ω := by
            trans ∑ _q ∈ opinionsPresent (ω Δₛ), (1 : ℝ)
            · simp
            · exact Finset.sum_congr rfl fun q hq =>
                (if_neg (isolated_not_consensus _ q hq hyes.1)).symm
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hXnn q ω
      have hpart : (∑ q ∈ C, X q ω) = (∑ q ∈ small, X q ω) + ∑ q ∈ large, X q ω :=
        (Finset.sum_filter_add_sum_filter_not C (fun q => mass q ≤ limit) (fun q => X q ω)).symm
      rw [hpart] at hcount
      have hboundL : (∑ q ∈ large, X q ω) ≤ (large.card : ℝ) := by
        trans ∑ _q ∈ large, (1 : ℝ)
        · exact Finset.sum_le_sum fun q _ => by dsimp [X]; split_ifs <;> norm_num
        · simp
      dsimp only [D]
      linarith [hyes.2]
    · rw [Set.indicator_of_notMem hyes, mul_zero]
      exact Finset.sum_nonneg fun q _ => hXnn q ω
  have hI : Integrable (fun ω => D * Bad.indicator (1 : (ℕ → V → Fin k) → ℝ) ω) ν :=
    ((integrable_const 1).indicator hBad).const_mul D
  have hie := integral_mono_ae hI (integrable_finsetSum small (fun q _ => hintX q)) hpw
  rw [integral_const_mul, integral_indicator_one hBad, measureReal_def,
    integral_finsetSum _ (fun q _ => hintX q)] at hie
  have htotal : (∑ q ∈ small, ∫ ω, X q ω ∂ν) ≤ (small.card : ℝ) / 2 := by
    calc
      _ ≤ ∑ _q ∈ small, (1 / 2 : ℝ) := Finset.sum_le_sum hX
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hsplit : ((small.card : ℝ) + (large.card : ℝ)) = C.card := by
    have he := Finset.sum_filter_add_sum_filter_not C (fun q => mass q ≤ limit) (fun _ => (1 : ℝ))
    simpa [small, large, nsmul_eq_mul] using he
  have hnorm : (ν Bad).toReal ≤ 2 / 3 := by
    refine le_of_mul_le_mul_left ((hie.trans htotal).trans ?_) hD
    have hCN' : (C.card : ℝ) ≤ N := by exact_mod_cast hCN
    dsimp only [D]
    linarith only [hCN', hlarge, hsplit]
  have hBprob : ν Bad ≤ (2 / 3 : ℝ≥0∞) := by
    have hfinite : (2 / 3 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    apply (ENNReal.toReal_le_toReal (measure_ne_top ν Bad) hfinite).mp
    simpa [ENNReal.toReal_div] using hnorm
  exact hfail_le.trans hBprob
