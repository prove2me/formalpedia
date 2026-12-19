-- Prove2me | solution 1 for InfoDesignGames.Existence.em_compact_uhc
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:15:29.959917+00:00
-- url     : https://prove2.me/submissions/5322746b-908b-429f-9748-fc5ba4a359ae

import Mathlib
import Definitions.hex_29.hex_7f.Def_InfoDesignGames_Existence_Model
set_option autoImplicit false
namespace IDGAux

theorem isCompact_convexHull_fd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  set d := Module.finrank ℝ E
  let C : ℕ → Set E := fun n =>
    (fun p : (Fin n → ℝ) × (Fin n → E) => ∑ i, p.1 i • p.2 i) ''
      (stdSimplex ℝ (Fin n) ×ˢ Set.pi Set.univ (fun _ => s))
  have hC : ∀ n, IsCompact (C n) := by
    intro n
    refine IsCompact.image ?_ ?_
    · exact IsCompact.prod (isCompact_stdSimplex ℝ (Fin n)) (isCompact_univ_pi (fun _ => hs))
    · fun_prop
  have heq : convexHull ℝ s = ⋃ n ∈ Finset.range (d + 2), C n := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hι, z, w, hz, hai, hw, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d + 1 := (hai.card_le_finrank_succ).trans (Nat.succ_le_succ (Submodule.finrank_le _))
      let e := Fintype.equivFin ι
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨Fintype.card ι, by omega, ?_⟩
      refine ⟨(fun i => w (e.symm i), fun i => z (e.symm i)), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · rw [Equiv.sum_comp e.symm w]; exact hw1
      · intro i _; exact hz ⟨_, rfl⟩
      · show ∑ i, w (e.symm i) • z (e.symm i) = x
        rw [Equiv.sum_comp e.symm (fun i => w i • z i)]; exact hwx
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨n, _, p, ⟨hp1, hp2⟩, rfl⟩ := hx
      have hsub : ∀ i, p.2 i ∈ convexHull ℝ s := fun i => subset_convexHull ℝ s (hp2 i (Set.mem_univ _))
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hp1.1 i) hp1.2 (fun i _ => hsub i)
  rw [heq]
  exact (Finset.range (d+2)).isCompact_biUnion (fun n _ => hC n)

end IDGAux
namespace InfoDesignGames.Existence
open MeasureTheory Filter

theorem isClosed_lottery {α : Type} [Fintype α] : IsClosed {p : α → ℝ | AGT.IsLottery p} := by
  have : {p : α → ℝ | AGT.IsLottery p} = (⋂ a, {p : α → ℝ | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
    ext p; simp [AGT.IsLottery]
  rw [this]
  exact IsClosed.inter (isClosed_iInter fun a => isClosed_le (by fun_prop) (by fun_prop))
    (isClosed_eq (by fun_prop) (by fun_prop))

theorem isCompact_lottery {α : Type} [Fintype α] : IsCompact {p : α → ℝ | AGT.IsLottery p} := by
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ => isCompact_Icc (a := (0:ℝ)) (b := 1)))
    isClosed_lottery ?_
  intro p hp a _
  refine ⟨hp.1 a, ?_⟩
  rw [← hp.2]
  exact Finset.single_le_sum (fun b _ => hp.1 b) (Finset.mem_univ a)

def Lot (G : Game) : Set (AgentStrategy G) := {σ | IsAgentStrategy G σ}

theorem isCompact_Lot (G : Game) : IsCompact (Lot G) := by
  have : Lot G = Set.pi Set.univ (fun j => Set.pi Set.univ (fun _ : PrivateMessage G j =>
      {p : G.A j → ℝ | AGT.IsLottery p})) := by
    ext σ; simp [Lot, IsAgentStrategy]
  rw [this]
  exact isCompact_univ_pi (fun j => isCompact_univ_pi (fun _ => isCompact_lottery))

theorem continuous_agentPayoff (G : Game) (j : G.κ) {Z : Type} [TopologicalSpace Z]
    (x : Z → Profile G) (τ : Z → AgentStrategy G) (hx : Continuous x) (hτ : Continuous τ) :
    Continuous fun z => agentPayoff G (x z) (τ z) j := by
  unfold agentPayoff outcomeOf
  have h1 : ∀ i (θ : G.Θ i) (m : G.Msg i j), True := fun _ _ _ => trivial
  have hxx : ∀ i θ m, Continuous fun z => ((x z) i).val θ m := fun i θ m =>
    (continuous_apply m).comp ((continuous_apply θ).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp hx)))
  have hττ : ∀ j' t a, Continuous fun z => τ z j' t a := fun j' t a =>
    (continuous_apply a).comp ((continuous_apply t).comp ((continuous_apply j').comp hτ))
  refine continuous_finset_sum _ fun θ _ => continuous_finset_sum _ fun m _ =>
    continuous_finset_sum _ fun a _ => ?_
  refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_) ?_) continuous_const
  · exact continuous_finset_prod _ fun i _ => hxx i (θ i) (m i)
  · exact continuous_finset_prod _ fun j' _ => hττ j' _ (a j')

theorem continuous_designerPayoff (G : Game) (i : G.ι) {Z : Type} [TopologicalSpace Z]
    (x : Z → Profile G) (τ : Z → AgentStrategy G) (hx : Continuous x) (hτ : Continuous τ) :
    Continuous fun z => designerPayoff G i (x z) (outcomeOf G (τ z)) := by
  unfold designerPayoff outcomeOf
  have hxx : ∀ i θ m, Continuous fun z => ((x z) i).val θ m := fun i θ m =>
    (continuous_apply m).comp ((continuous_apply θ).comp (continuous_subtype_val.comp
      ((continuous_apply i).comp hx)))
  have hττ : ∀ j' t a, Continuous fun z => τ z j' t a := fun j' t a =>
    (continuous_apply a).comp ((continuous_apply t).comp ((continuous_apply j').comp hτ))
  refine continuous_finset_sum _ fun θ _ => continuous_finset_sum _ fun m _ =>
    continuous_finset_sum _ fun a _ => ?_
  refine Continuous.mul (Continuous.mul (Continuous.mul continuous_const ?_) ?_) continuous_const
  · exact continuous_finset_prod _ fun i _ => hxx i (θ i) (m i)
  · exact continuous_finset_prod _ fun j' _ => hττ j' _ (a j')

theorem isClosed_bne (G : Game) :
    IsClosed {p : Profile G × AgentStrategy G | IsBNE G p.1 p.2} := by
  have : {p : Profile G × AgentStrategy G | IsBNE G p.1 p.2} =
      (⋂ j, ⋂ t, {p : Profile G × AgentStrategy G | p.2 j t ∈ {q : G.A j → ℝ | AGT.IsLottery q}}) ∩
      ⋂ j, ⋂ (σ' : PrivateMessage G j → G.A j → ℝ), ⋂ (_ : ∀ t, AGT.IsLottery (σ' t)),
        {p : Profile G × AgentStrategy G | agentPayoff G p.1 (Function.update p.2 j σ') j ≤
          agentPayoff G p.1 p.2 j} := by
    ext p
    simp only [IsBNE, IsAgentStrategy, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [this]
  refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun t => ?_)
    (isClosed_iInter fun j => isClosed_iInter fun σ' => isClosed_iInter fun _ => ?_)
  · exact isClosed_lottery.preimage ((continuous_apply t).comp ((continuous_apply j).comp continuous_snd))
  · have hupd : Continuous fun p : Profile G × AgentStrategy G => Function.update p.2 j σ' :=
      Continuous.update (f := fun p : Profile G × AgentStrategy G => p.2) continuous_snd j
        (g := fun _ => σ') continuous_const
    have h1 := continuous_agentPayoff G j (fun p : Profile G × AgentStrategy G => p.1)
      (fun p => Function.update p.2 j σ') continuous_fst hupd
    have h2 := continuous_agentPayoff G j (fun p : Profile G × AgentStrategy G => p.1)
      (fun p => p.2) continuous_fst continuous_snd
    exact isClosed_le h1 h2

def BNEset (G : Game) (x : Profile G) : Set (AgentStrategy G) := {σ | IsBNE G x σ}

def Pset (G : Game) (x : Profile G) : Set (G.ι → ℝ) :=
  (fun σ i => designerPayoff G i x (outcomeOf G σ)) '' BNEset G x

theorem isCompact_BNEset (G : Game) (x : Profile G) : IsCompact (BNEset G x) := by
  refine IsCompact.of_isClosed_subset (isCompact_Lot G) ?_ (fun σ hσ => hσ.1)
  exact (isClosed_bne G).preimage (Continuous.prodMk continuous_const continuous_id)

theorem isCompact_Pset (G : Game) (x : Profile G) : IsCompact (Pset G x) := by
  refine (isCompact_BNEset G x).image ?_
  refine continuous_pi fun i => ?_
  exact continuous_designerPayoff G i (fun _ => x) id continuous_const continuous_id

theorem Pset_uhc (G : Game) : IsUHC (Pset G) := by
  intro x V hV hsub
  haveI : CompactSpace (Lot G) := isCompact_iff_compactSpace.mp (isCompact_Lot G)
  let Q : Set (Profile G × Lot G) := {q | IsBNE G q.1 q.2.1 ∧
    (fun i => designerPayoff G i q.1 (outcomeOf G q.2.1)) ∈ Vᶜ}
  have hQ : IsClosed Q := by
    refine IsClosed.inter ?_ ?_
    · exact (isClosed_bne G).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · refine hV.isClosed_compl.preimage ?_
      refine continuous_pi fun i => ?_
      exact continuous_designerPayoff G i (fun q : Profile G × Lot G => q.1)
        (fun q => q.2.1) continuous_fst (continuous_subtype_val.comp continuous_snd)
  have hproj : IsClosed (Prod.fst '' Q) := isClosedMap_fst_of_compactSpace _ hQ
  have hx : x ∉ Prod.fst '' Q := by
    rintro ⟨q, hq, rfl⟩
    exact hq.2 (hsub ⟨q.2.1, hq.1, rfl⟩)
  filter_upwards [hproj.isOpen_compl.mem_nhds hx] with x' hx' w hw
  obtain ⟨σ, hσ, rfl⟩ := hw
  by_contra hnot
  exact hx' ⟨(x', ⟨σ, hσ.1⟩), ⟨hσ, hnot⟩, rfl⟩

end InfoDesignGames.Existence
namespace InfoDesignGames.Existence
open MeasureTheory Filter

theorem measurable_outcomeOf (G : Game) : Measurable (outcomeOf G) := by
  refine measurable_pi_lambda _ fun m => measurable_pi_lambda _ fun a => ?_
  unfold outcomeOf
  refine Finset.measurable_prod _ fun j _ => ?_
  exact (measurable_pi_apply (a j)).comp ((measurable_pi_apply _).comp (measurable_pi_apply j))

theorem continuous_outcomeOf (G : Game) : Continuous (outcomeOf G) := by
  refine continuous_pi fun m => continuous_pi fun a => ?_
  unfold outcomeOf
  refine continuous_finsetProd _ fun j _ => ?_
  exact (continuous_apply (a j)).comp ((continuous_apply _).comp (continuous_apply j))

theorem isCompact_Sset (G : Game) (x : Profile G) : IsCompact (outcomeOf G '' BNEset G x) :=
  (isCompact_BNEset G x).image (continuous_outcomeOf G)

instance deviceLaw_prob : IsProbabilityMeasure deviceLaw := by
  unfold deviceLaw
  exact (inferInstance : IsProbabilityMeasure (volume : Measure unitInterval))

theorem EM_subset_hull (G : Game) (x : Profile G) :
    EM G x ⊆ convexHull ℝ (outcomeOf G '' BNEset G x) := by
  rintro y ⟨s, hs, hae, rfl⟩
  have hS := isCompact_Sset G x
  obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
  have hf : Measurable fun ω => outcomeOf G (s ω) := (measurable_outcomeOf G).comp hs
  have hmem : ∀ᵐ ω ∂deviceLaw, outcomeOf G (s ω) ∈ convexHull ℝ (outcomeOf G '' BNEset G x) := by
    filter_upwards [hae] with ω hω
    exact subset_convexHull ℝ _ ⟨s ω, hω, rfl⟩
  have hfi : Integrable (fun ω => outcomeOf G (s ω)) deviceLaw := by
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [hae] with ω hω
    exact hC _ ⟨s ω, hω, rfl⟩
  have key := Convex.integral_mem (convex_convexHull ℝ _) ((IDGAux.isCompact_convexHull_fd hS).isClosed) hmem hfi
  convert key using 1
  funext m a
  have := ContinuousLinearMap.integral_comp_comm
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Action G => ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Message G => Action G → ℝ) m)) hfi
  simpa using this

theorem BNE_sub_EM (G : Game) (x : Profile G) :
    outcomeOf G '' BNEset G x ⊆ EM G x := by
  rintro _ ⟨σ, hσ, rfl⟩
  refine ⟨fun _ => σ, measurable_const, Filter.Eventually.of_forall fun _ => hσ, ?_⟩
  funext m a
  simp

end InfoDesignGames.Existence
namespace InfoDesignGames.Existence
open MeasureTheory Filter

theorem integral_Icc_transfer (w : Set.Icc (0:ℝ) 1 → ℝ) :
    ∫ ω, w ω ∂deviceLaw = ∫ t in (0:ℝ)..1, w (Set.projIcc 0 1 zero_le_one t) := by
  have h := integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Icc (0:ℝ) 1)
    measurableSet_Icc (fun t => w (Set.projIcc 0 1 zero_le_one t))
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← h]
  unfold deviceLaw
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [Set.projIcc_val]

theorem intInt_transfer (w : Set.Icc (0:ℝ) 1 → ℝ) (hw : Integrable w deviceLaw) :
    IntervalIntegrable (fun t => w (Set.projIcc 0 1 zero_le_one t)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
  refine hw.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp [Set.projIcc_val]

theorem scale_int (f : ℝ → ℝ) (c : ℝ) (hc : 0 < c) (h : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t => f (t / c)) volume 0 c := by
  have := h.comp_mul_left (c := c⁻¹)
  simpa [div_eq_inv_mul, hc.ne'] using this

theorem mix_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (u1 u2 : Set.Icc (0:ℝ) 1 → ℝ) (h1 : Integrable u1 deviceLaw) (h2 : Integrable u2 deviceLaw) :
    ∫ ω, (if (ω : ℝ) ≤ a then u1 (Set.projIcc 0 1 zero_le_one ((ω : ℝ) / a))
        else u2 (Set.projIcc 0 1 zero_le_one (((ω : ℝ) - a) / b))) ∂deviceLaw
      = a * ∫ ω, u1 ω ∂deviceLaw + b * ∫ ω, u2 ω ∂deviceLaw := by
  set f1 : ℝ → ℝ := fun t => u1 (Set.projIcc 0 1 zero_le_one t) with hf1
  set f2 : ℝ → ℝ := fun t => u2 (Set.projIcc 0 1 zero_le_one t) with hf2
  have i1 := intInt_transfer u1 h1
  have i2 := intInt_transfer u2 h2
  rw [integral_Icc_transfer u1, integral_Icc_transfer u2, integral_Icc_transfer]
  have ha1 : a ≤ 1 := by linarith
  have hb' : 1 - a = b := by linarith
  set W : ℝ → ℝ := fun t => if t ≤ a then f1 (t / a) else f2 ((t - a) / b) with hW
  have hWeq : ∀ t ∈ Set.uIcc (0:ℝ) 1, (if ((Set.projIcc 0 1 zero_le_one t : Set.Icc (0:ℝ) 1) : ℝ) ≤ a then
      u1 (Set.projIcc 0 1 zero_le_one (((Set.projIcc 0 1 zero_le_one t : Set.Icc (0:ℝ) 1) : ℝ) / a))
      else u2 (Set.projIcc 0 1 zero_le_one ((((Set.projIcc 0 1 zero_le_one t : Set.Icc (0:ℝ) 1) : ℝ) - a) / b)))
      = W t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp [hW, hf1, hf2, Set.projIcc_of_mem _ ht]
  rw [intervalIntegral.integral_congr hWeq]
  have p1 : IntervalIntegrable (fun t => f1 (t / a)) volume 0 a := scale_int f1 a ha i1
  have p2 : IntervalIntegrable (fun t => f2 ((t - a) / b)) volume a 1 := by
    have h := (scale_int f2 b hb i2).comp_sub_right a
    simpa [add_comm, hab] using h
  have w1 : IntervalIntegrable W volume 0 a := by
    refine p1.congr ?_
    intro t ht
    rw [Set.uIoc_of_le ha.le] at ht
    simp [hW, ht.2]
  have w2 : IntervalIntegrable W volume a 1 := by
    refine p2.congr ?_
    intro t ht
    rw [Set.uIoc_of_le ha1] at ht
    simp [hW, not_le.mpr ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals w1 w2]
  have e1 : ∫ t in (0:ℝ)..a, W t = a * ∫ t in (0:ℝ)..1, f1 t := by
    rw [intervalIntegral.integral_congr (g := fun t => f1 (t / a))]
    · rw [intervalIntegral.integral_comp_div (fun t => f1 t) ha.ne']
      simp [div_self ha.ne']
    · intro t ht
      rw [Set.uIcc_of_le ha.le] at ht
      simp [hW, ht.2]
  have e2 : ∫ t in a..1, W t = b * ∫ t in (0:ℝ)..1, f2 t := by
    rw [intervalIntegral.integral_congr_ae (g := fun t => f2 ((t - a) / b))]
    · have := intervalIntegral.integral_comp_sub_right (fun t => f2 (t / b)) (a := a) (b := 1) a
      rw [this, intervalIntegral.integral_comp_div (fun t => f2 t) hb.ne']
      simp [div_self hb.ne', hb']
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le ha1] at ht
      simp [hW, not_le.mpr ht.1]
  rw [e1, e2]

end InfoDesignGames.Existence
namespace InfoDesignGames.Existence
open MeasureTheory Filter

theorem integrable_outcome_coord (G : Game) (x : Profile G) (s : Set.Icc (0:ℝ) 1 → AgentStrategy G)
    (hs : Measurable s) (hae : ∀ᵐ ω ∂deviceLaw, IsBNE G x (s ω)) (m : Message G) (a : Action G) :
    Integrable (fun ω => outcomeOf G (s ω) m a) deviceLaw := by
  have hS := isCompact_Sset G x
  obtain ⟨C, hC⟩ := hS.isBounded.exists_norm_le
  have hf : Measurable fun ω => outcomeOf G (s ω) := (measurable_outcomeOf G).comp hs
  have hfi : Integrable (fun ω => outcomeOf G (s ω)) deviceLaw := by
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [hae] with ω hω
    exact hC _ ⟨s ω, hω, rfl⟩
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Action G => ℝ) a).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Message G => Action G → ℝ) m)).integrable_comp hfi)

theorem ae_affine (p : ℝ → Prop) (h : ∀ᵐ u ∂(volume : Measure ℝ), p u) (c d : ℝ) (hc : c ≠ 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), p (t * c + d) := by
  rw [ae_iff] at h ⊢
  have e : {t : ℝ | ¬ p (t * c + d)} = (fun t => t * c) ⁻¹' ((fun u => u + d) ⁻¹' {u | ¬ p u}) := by
    ext t; simp
  rw [e, Real.volume_preimage_mul_right hc, measure_preimage_add_right, h]
  simp

theorem ae_pull (P : Set.Icc (0:ℝ) 1 → Prop) (h : ∀ᵐ ω ∂deviceLaw, P ω) :
    ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Icc (0:ℝ) 1 → P (Set.projIcc 0 1 zero_le_one t) := by
  have h' : ∀ᵐ ω : Set.Icc (0:ℝ) 1 ∂(Measure.comap (Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) volume),
      (fun t : ℝ => P (Set.projIcc 0 1 zero_le_one t)) (ω : ℝ) := by
    filter_upwards [h] with ω hω
    simpa [Set.projIcc_val] using hω
  have h'' := (ae_restrict_iff_subtype (μ := (volume : Measure ℝ)) measurableSet_Icc
    (p := fun t : ℝ => P (Set.projIcc 0 1 zero_le_one t))).mpr h'
  exact (ae_restrict_iff' measurableSet_Icc).mp h''

end InfoDesignGames.Existence
namespace InfoDesignGames.Existence
open MeasureTheory Filter

theorem ae_push (Q : Set.Icc (0:ℝ) 1 → Prop)
    (h : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Set.Icc (0:ℝ) 1 → Q (Set.projIcc 0 1 zero_le_one t)) :
    ∀ᵐ ω ∂deviceLaw, Q ω := by
  have h1 := (ae_restrict_iff' (μ := (volume : Measure ℝ)) measurableSet_Icc).mpr h
  have h2 := (ae_restrict_iff_subtype (μ := (volume : Measure ℝ)) measurableSet_Icc
    (p := fun t : ℝ => Q (Set.projIcc 0 1 zero_le_one t))).mp h1
  filter_upwards [h2] with ω hω
  simpa [Set.projIcc_val] using hω

theorem EM_convex (G : Game) (x : Profile G) : Convex ℝ (EM G x) := by
  rw [convex_iff_forall_pos]
  rintro _ ⟨s1, hs1, hae1, rfl⟩ _ ⟨s2, hs2, hae2, rfl⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  let s : Set.Icc (0:ℝ) 1 → AgentStrategy G := fun ω =>
    if (ω : ℝ) ≤ a then s1 (Set.projIcc 0 1 zero_le_one ((ω : ℝ) / a))
      else s2 (Set.projIcc 0 1 zero_le_one (((ω : ℝ) - a) / b))
  refine ⟨s, ?_, ?_, ?_⟩
  · refine Measurable.ite (measurableSet_le measurable_subtype_coe measurable_const) ?_ ?_
    · exact hs1.comp (continuous_projIcc.comp (continuous_subtype_val.div_const a)).measurable
    · exact hs2.comp (continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const b)).measurable
  · have A1 := ae_affine _ (ae_pull _ hae1) a⁻¹ 0 (inv_ne_zero ha.ne')
    have A2 := ae_affine _ (ae_pull _ hae2) b⁻¹ (-a / b) (inv_ne_zero hb.ne')
    refine ae_push _ ?_
    filter_upwards [A1, A2] with t h1 h2 ht
    have hp : Set.projIcc 0 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht
    by_cases hle : t ≤ a
    · have hm : t * a⁻¹ + 0 ∈ Set.Icc (0:ℝ) 1 := by
        refine ⟨by simpa using mul_nonneg ht.1 (inv_nonneg.mpr ha.le), ?_⟩
        rw [add_zero, ← div_eq_mul_inv, div_le_one ha]; exact hle
      have := h1 hm
      simpa [s, hp, hle, div_eq_mul_inv] using this
    · have hlt : a < t := not_le.mp hle
      have hm : t * b⁻¹ + (-a / b) ∈ Set.Icc (0:ℝ) 1 := by
        have e : t * b⁻¹ + (-a / b) = (t - a) / b := by field_simp; ring
        rw [e]
        refine ⟨div_nonneg (by linarith) hb.le, ?_⟩
        rw [div_le_one hb]; linarith [ht.2]
      have := h2 hm
      have e : t * b⁻¹ + (-a / b) = (t - a) / b := by field_simp; ring
      simp only [e] at this
      simpa [s, hp, hle] using this
  · funext m a'
    have I1 := integrable_outcome_coord G x s1 hs1 hae1 m a'
    have I2 := integrable_outcome_coord G x s2 hs2 hae2 m a'
    have hM := mix_integral a b ha hb hab _ _ I1 I2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hM]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : (ω : ℝ) ≤ a <;> simp [s, h]

end InfoDesignGames.Existence
namespace InfoDesignGames.Existence

theorem EM_eq (G : Game) (x : Profile G) :
    EM G x = convexHull ℝ (outcomeOf G '' BNEset G x) :=
  Set.Subset.antisymm (EM_subset_hull G x) (convexHull_min (BNE_sub_EM G x) (EM_convex G x))

end InfoDesignGames.Existence
namespace InfoDesignGames.Existence
open MeasureTheory Filter

theorem Sset_uhc (G : Game) : IsUHC (fun x : Profile G => outcomeOf G '' BNEset G x) := by
  intro x V hV hsub
  haveI : CompactSpace (Lot G) := isCompact_iff_compactSpace.mp (isCompact_Lot G)
  let Q : Set (Profile G × Lot G) := {q | IsBNE G q.1 q.2.1 ∧ outcomeOf G q.2.1 ∈ Vᶜ}
  have hQ : IsClosed Q := by
    refine IsClosed.inter ?_ ?_
    · exact (isClosed_bne G).preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    · exact hV.isClosed_compl.preimage ((continuous_outcomeOf G).comp (continuous_subtype_val.comp continuous_snd))
  have hproj : IsClosed (Prod.fst '' Q) := isClosedMap_fst_of_compactSpace _ hQ
  have hx : x ∉ Prod.fst '' Q := by
    rintro ⟨q, hq, rfl⟩
    exact hq.2 (hsub ⟨q.2.1, hq.1, rfl⟩)
  filter_upwards [hproj.isOpen_compl.mem_nhds hx] with x' hx' w hw
  obtain ⟨σ, hσ, rfl⟩ := hw
  by_contra hnot
  exact hx' ⟨(x', ⟨σ, hσ.1⟩), ⟨hσ, hnot⟩, rfl⟩

theorem main (G : Game) :
    (∀ x : Profile G, IsCompact (EM G x) ∧ Convex ℝ (EM G x)) ∧
      IsUHC (EM G) := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [EM_eq]
    exact ⟨IDGAux.isCompact_convexHull_fd (isCompact_Sset G x), convex_convexHull ℝ _⟩
  · intro x V hV hsub
    rw [EM_eq] at hsub
    have hK : IsCompact (convexHull ℝ (outcomeOf G '' BNEset G x)) :=
      IDGAux.isCompact_convexHull_fd (isCompact_Sset G x)
    obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hV hsub
    have hsub2 : outcomeOf G '' BNEset G x ⊆ Metric.thickening δ (outcomeOf G '' BNEset G x) :=
      Metric.self_subset_thickening hδ _
    filter_upwards [Sset_uhc G x _ Metric.isOpen_thickening hsub2] with x' hx'
    rw [EM_eq]
    refine (convexHull_min ?_ ((convex_convexHull ℝ (outcomeOf G '' BNEset G x)).thickening δ)).trans hth
    exact hx'.trans (Metric.thickening_subset_of_subset δ (subset_convexHull ℝ _))

end InfoDesignGames.Existence

theorem solution (G : InfoDesignGames.Existence.Game) :
    (∀ x : InfoDesignGames.Existence.Profile G,
      IsCompact (InfoDesignGames.Existence.EM G x) ∧
        Convex ℝ (InfoDesignGames.Existence.EM G x)) ∧
      InfoDesignGames.Existence.IsUHC (InfoDesignGames.Existence.EM G) :=
  InfoDesignGames.Existence.main G
