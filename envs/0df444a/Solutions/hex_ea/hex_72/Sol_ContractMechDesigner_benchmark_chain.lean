-- Prove2me | solution 1 for ContractMechDesigner.benchmark_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:00:59.566254+00:00
-- url     : https://prove2.me/submissions/af4c1a22-c430-4eaa-81df-d1cd8f717136

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism
import Definitions.hex_36.hex_a1.Def_ContractMechDesigner_Benchmarks

open MeasureTheory ProbabilityTheory Set

namespace CMDAux
open ContractMechDesigner


/-- Support of a pushforward along a homeomorphism. -/
theorem mem_support_map_homeomorph (μ : Measure ℝ) (e : ℝ ≃ₜ ℝ) (x : ℝ) :
    x ∈ (μ.map e).support ↔ e.symm x ∈ μ.support := by
  have hmap : μ.map e = μ.map e.toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  constructor
  · intro h V hV
    have hU : e.symm ⁻¹' V ∈ nhds x := e.symm.continuous.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' (e.symm ⁻¹' V) = V := by
      ext y; simp
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : (e.toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = e ⁻¹' U := rfl
    rw [this]
    apply e.continuous.continuousAt.preimage_mem_nhds
    simpa using hU

/-- The map `c ↦ a - c` as a homeomorphism (its own inverse). -/
def negShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun c := a - c
  invFun c := a - c
  left_inv c := by simp
  right_inv c := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_negShift (μ : Measure ℝ) (a x : ℝ) :
    x ∈ (μ.map fun c => a - c).support ↔ a - x ∈ μ.support := by
  have : (fun c => a - c) = (negShift a : ℝ → ℝ) := rfl
  rw [this, mem_support_map_homeomorph]
  rfl

/-- The map `c ↦ (a j - c j)_j` as a homeomorphism of `Fin n → ℝ`. -/
def negShiftPi {n : ℕ} (a : Fin n → ℝ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  Homeomorph.piCongrRight fun j => negShift (a j)

theorem negShiftPi_apply {n : ℕ} (a c : Fin n → ℝ) :
    (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) c = fun j => a j - c j := rfl

theorem pi_map_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) :
    Measure.pi (fun j => (G j).map fun c => a j - c) =
      (Measure.pi G).map fun c => fun j => a j - c j := by
  rw [Measure.pi_map_pi (fun i => by fun_prop)]

theorem integral_pi_negShift {n : ℕ} (G : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (G i)]
    (a : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    ∫ v, f v ∂(Measure.pi fun j => (G j).map fun c => a j - c) =
      ∫ c, f (fun j => a j - c j) ∂(Measure.pi G) := by
  rw [pi_map_negShift]
  have : (fun c : Fin n → ℝ => fun j => a j - c j) = (negShiftPi a : (Fin n → ℝ) → (Fin n → ℝ)) :=
    rfl
  rw [this, (negShiftPi a).isClosedEmbedding.integral_map]
  rfl



theorem measurable_density (μ : Measure ℝ) : Measurable (density μ) := by
  unfold density
  exact measurable_derivWithin_Ici _

theorem measurable_virtualValue (μ : Measure ℝ) : Measurable (virtualValue μ) := by
  unfold virtualValue
  have h1 : Measurable (cdf μ) := (cdf μ).mono.measurable
  exact measurable_id.sub ((measurable_const.sub h1).div (measurable_density μ))

theorem measurableSet_vvDomain (μ : Measure ℝ) : MeasurableSet (vvDomain μ) := by
  have h1 : Measurable (cdf μ) := (cdf μ).mono.measurable
  have : vvDomain μ = μ.support ∩ ({z | cdf μ z = 1} ∪ {z | 0 < density μ z}) := by
    ext z; simp only [vvDomain, mem_setOf_eq, mem_inter_iff, mem_union]
  rw [this]
  exact Measure.isClosed_support.measurableSet.inter
    ((measurableSet_eq_fun h1 measurable_const).union
      (measurableSet_lt measurable_const (measurable_density μ)))

theorem measurableSet_vwmWins {n : ℕ} (laws : Fin n → Measure ℝ) (i : Fin n) :
    MeasurableSet {v : Fin n → ℝ | vwmWins laws v i} := by
  have hD : ∀ j, MeasurableSet {v : Fin n → ℝ | v j ∈ vvDomain (laws j)} := fun j =>
    (measurable_pi_apply j) (measurableSet_vvDomain _)
  have hV : ∀ j, Measurable fun v : Fin n → ℝ => virtualValue (laws j) (v j) := fun j =>
    (measurable_virtualValue _).comp (measurable_pi_apply j)
  have e : {v : Fin n → ℝ | vwmWins laws v i} =
      {v | v i ∈ vvDomain (laws i)} ∩ {v | 0 ≤ virtualValue (laws i) (v i)} ∩
        (⋂ j, ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)})) ∩
        (⋂ j, ⋂ (_ : j < i), ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) < virtualValue (laws i) (v i)})) := by
    ext v
    simp only [vwmWins, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun j => (em _).elim (fun h => Or.inr (h3 j h)) Or.inl⟩,
        fun j hj => (em _).elim (fun h => Or.inr (h4 j hj h)) Or.inl⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun j hj => (h3 j).resolve_left (not_not.2 hj),
        fun j hji hj => (h4 j hji).resolve_left (not_not.2 hj)⟩
  rw [e]
  refine ((hD i).inter (measurableSet_le measurable_const (hV i))).inter
    (MeasurableSet.iInter fun j => (hD j).compl.union (measurableSet_le (hV j) (hV i))) |>.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hD j).compl.union (measurableSet_lt (hV j) (hV i)))



/-- The translation `w ↦ w + a` as a homeomorphism. -/
def addShift (a : ℝ) : ℝ ≃ₜ ℝ where
  toFun w := w + a
  invFun w := w - a
  left_inv w := by simp
  right_inv w := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem mem_support_map_add (μ : Measure ℝ) (a z : ℝ) :
    z ∈ (μ.map fun w => w + a).support ↔ z - a ∈ μ.support := by
  have hmap : μ.map (fun w => w + a) = μ.map (addShift a).toMeasurableEquiv := rfl
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall, hmap]
  have hcont1 : Continuous fun w : ℝ => w + a := by fun_prop
  have hcont2 : Continuous fun w : ℝ => w - a := by fun_prop
  constructor
  · intro h V hV
    have hU : (fun w => w - a) ⁻¹' V ∈ nhds z := hcont2.continuousAt.preimage_mem_nhds hV
    have := h _ hU
    rw [MeasurableEquiv.map_apply] at this
    have hpre : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' ((fun w => w - a) ⁻¹' V) = V := by
      ext y; simp [addShift]
    rwa [hpre] at this
  · intro h U hU
    rw [MeasurableEquiv.map_apply]
    apply h
    have : ((addShift a).toMeasurableEquiv : ℝ → ℝ) ⁻¹' U = (fun w => w + a) ⁻¹' U := rfl
    rw [this]
    apply hcont1.continuousAt.preimage_mem_nhds
    simpa using hU

instance isProbabilityMeasure_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsProbabilityMeasure (μ.map fun w => w + a) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

theorem cdf_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    cdf (μ.map fun w => w + a) z = cdf μ (z - a) := by
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  ext w; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith

theorem cdf_map_add_fun (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    (cdf (μ.map fun w => w + a) : ℝ → ℝ) = fun z => cdf μ (z - a) := by
  funext z; exact cdf_map_add μ a z

theorem density_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    density (μ.map fun w => w + a) z = density μ (z - a) := by
  unfold density
  rw [cdf_map_add_fun, derivWithin_comp_sub_const]
  congr 1
  ext y
  simp only [Set.mem_vadd_set, mem_Ici, vadd_eq_add]
  constructor
  · rintro ⟨x, hx, rfl⟩; linarith
  · intro hy; exact ⟨y + a, by linarith, by ring⟩

theorem virtualValue_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    virtualValue (μ.map fun w => w + a) z = virtualValue μ (z - a) + a := by
  unfold virtualValue
  rw [density_map_add, cdf_map_add]
  ring

theorem hazardRate_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    hazardRate (μ.map fun w => w + a) z = hazardRate μ (z - a) := by
  unfold hazardRate
  rw [density_map_add, cdf_map_add]

theorem mem_vvDomain_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a z : ℝ) :
    z ∈ vvDomain (μ.map fun w => w + a) ↔ z - a ∈ vvDomain μ := by
  simp only [vvDomain, mem_setOf_eq, mem_support_map_add, cdf_map_add, density_map_add]

theorem survival_map_add (μ : Measure ℝ) (a p : ℝ) :
    survival (μ.map fun w => w + a) p = survival μ (p - a) := by
  unfold survival
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext w; simp only [mem_preimage, mem_Ici]; constructor <;> intro h <;> linarith

theorem isRegular_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsRegular (μ.map fun w => w + a) ↔ IsRegular μ := by
  -- reduce both directions to a single implication applied with `a` and `-a`
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsRegular ν → IsRegular (ν.map fun w => w + b) := by
    intro ν _ b ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [mem_vvDomain_map_add] at hx hy
      rw [virtualValue_map_add, virtualValue_map_add]
      have := h1 hx hy (by linarith)
      linarith
    · intro z hz hzv y hy
      rw [mem_support_map_add] at hz hy
      rw [mem_vvDomain_map_add] at hzv
      have := h2 _ hz hzv _ hy
      linarith
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

theorem isMHR_map_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    IsMHR (μ.map fun w => w + a) ↔ IsMHR μ := by
  have key : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (b : ℝ),
      IsMHR ν → IsMHR (ν.map fun w => w + b) := by
    intro ν _ b h x hx y hy hxy
    simp only [mem_setOf_eq, mem_support_map_add, cdf_map_add] at hx hy
    rw [hazardRate_map_add, hazardRate_map_add]
    exact h hx hy (by linarith)
  constructor
  · intro h
    have h' := key _ (-a) h
    have e : ((μ.map fun w => w + a).map fun w => w + -a) = μ := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun w : ℝ => w + -a) ∘ fun w => w + a) = id := by funext w; simp
      rw [this, Measure.map_id]
    rwa [e] at h'
  · exact key μ a

/-- The contracted law is the contribution law translated by `⟨t, γ_i⟩ − r_i`. -/
theorem contractedLaw_eq_map {n m : ℕ} (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    contractedLaw I t i = (contribLaw I i).map fun w => w + (payment I t i - reward I i) := by
  unfold contractedLaw contribLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext c
  simp only [Function.comp]
  ring

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

/-- Winner event with a common threshold `x` on the virtual values. -/
def winSet (laws : Fin n → Measure ℝ) (x : ℝ) (i : Fin n) : Set (Fin n → ℝ) :=
  {w | w i ∈ vvDomain (laws i) ∧ x ≤ virtualValue (laws i) (w i) ∧
    (∀ j, w j ∈ vvDomain (laws j) → virtualValue (laws j) (w j) ≤ virtualValue (laws i) (w i)) ∧
    (∀ j, j < i → w j ∈ vvDomain (laws j) →
      virtualValue (laws j) (w j) < virtualValue (laws i) (w i))}

/-- Some agent has a real virtual value at least `x`. -/
def anySet (laws : Fin n → Measure ℝ) (x : ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ i, w i ∈ vvDomain (laws i) ∧ x ≤ virtualValue (laws i) (w i)}

theorem measurableSet_anySet (laws : Fin n → Measure ℝ) (x : ℝ) :
    MeasurableSet (anySet laws x) := by
  have : anySet laws x = ⋃ i, ({w : Fin n → ℝ | w i ∈ vvDomain (laws i)} ∩
      {w | x ≤ virtualValue (laws i) (w i)}) := by
    ext w; simp [anySet]
  rw [this]
  exact MeasurableSet.iUnion fun i =>
    ((measurable_pi_apply i) (measurableSet_vvDomain _)).inter
      (measurableSet_le measurable_const ((measurable_virtualValue _).comp (measurable_pi_apply i)))

theorem winSet_disjoint (laws : Fin n → Measure ℝ) (x : ℝ) {i k : Fin n} (hik : i ≠ k) :
    Disjoint (winSet laws x i) (winSet laws x k) := by
  rw [Set.disjoint_left]
  rintro w ⟨hi1, _, hi3, hi4⟩ ⟨hk1, _, hk3, hk4⟩
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk4 i h hi1; have := hi3 k hk1; linarith
  · have := hi4 k h hk1; have := hk3 i hi1; linarith

theorem iUnion_winSet (laws : Fin n → Measure ℝ) (x : ℝ) :
    ⋃ i, winSet laws x i = anySet laws x := by
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, h1, h2, _⟩; exact ⟨i, h1, h2⟩
  · rintro ⟨i0, h1, h2⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun j => w j ∈ vvDomain (laws j)
    have hS : S.Nonempty := ⟨i0, by simp [S, h1]⟩
    let φ : Fin n → ℝ := fun j => virtualValue (laws j) (w j)
    let mx := S.sup' hS φ
    let T : Finset (Fin n) := S.filter fun j => φ j = mx
    have hT : T.Nonempty := by
      obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hS φ
      exact ⟨j, by simp [T, hj, hjm, mx]⟩
    let i := T.min' hT
    have hiT : i ∈ T := Finset.min'_mem T hT
    have hiS : i ∈ S := (Finset.mem_filter.1 hiT).1
    have hiφ : φ i = mx := (Finset.mem_filter.1 hiT).2
    have hiD : w i ∈ vvDomain (laws i) := (Finset.mem_filter.1 hiS).2
    have hle : ∀ j, w j ∈ vvDomain (laws j) → φ j ≤ φ i := by
      intro j hj
      rw [hiφ]
      exact Finset.le_sup' φ (by simp [S, hj])
    refine ⟨i, hiD, ?_, hle, ?_⟩
    · have := hle i0 h1; exact le_trans h2 this
    · intro j hji hj
      rcases (hle j hj).lt_or_eq with h | h
      · exact h
      · exfalso
        have hjT : j ∈ T := by simp [T, S, hj, h, hiφ]
        have := Finset.min'_le T j hjT
        exact absurd hji (not_lt.2 this)

theorem measurableSet_winSet (laws : Fin n → Measure ℝ) (x : ℝ) (i : Fin n) :
    MeasurableSet (winSet laws x i) := by
  have hD : ∀ j, MeasurableSet {v : Fin n → ℝ | v j ∈ vvDomain (laws j)} := fun j =>
    (measurable_pi_apply j) (measurableSet_vvDomain _)
  have hV : ∀ j, Measurable fun v : Fin n → ℝ => virtualValue (laws j) (v j) := fun j =>
    (measurable_virtualValue _).comp (measurable_pi_apply j)
  have e : winSet laws x i =
      {v | v i ∈ vvDomain (laws i)} ∩ {v | x ≤ virtualValue (laws i) (v i)} ∩
        (⋂ j, ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) ≤ virtualValue (laws i) (v i)})) ∩
        (⋂ j, ⋂ (_ : j < i), ({v | v j ∈ vvDomain (laws j)}ᶜ ∪
          {v | virtualValue (laws j) (v j) < virtualValue (laws i) (v i)})) := by
    ext v
    simp only [winSet, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨⟨h1, h2⟩, fun j => (em _).elim (fun h => Or.inr (h3 j h)) Or.inl⟩,
        fun j hj => (em _).elim (fun h => Or.inr (h4 j hj h)) Or.inl⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨h1, h2, fun j hj => (h3 j).resolve_left (not_not.2 hj),
        fun j hji hj => (h4 j hji).resolve_left (not_not.2 hj)⟩
  rw [e]
  refine ((hD i).inter (measurableSet_le measurable_const (hV i))).inter
    (MeasurableSet.iInter fun j => (hD j).compl.union (measurableSet_le (hV j) (hV i))) |>.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (hD j).compl.union (measurableSet_lt (hV j) (hV i)))

theorem sum_winSet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (x : ℝ) :
    ∑ i, (P (winSet laws x i)).toReal = (P (anySet laws x)).toReal := by
  rw [← iUnion_winSet, measure_iUnion (fun i k hik => winSet_disjoint laws x hik)
    (measurableSet_winSet laws x), ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _),
    tsum_fintype]

/-- Principal's utility for identical reward profiles. -/
theorem utility_identical {m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (hγ : ∀ i, gamma I i = γ)
    (t : Fin m → ℝ) :
    principalUtility I t = (∑ j, γ j - ∑ j, t j * γ j) *
      ∑ i, ((Measure.pi fun j => contribLaw I j)
        (winSet (contribLaw I) (∑ j, γ j - ∑ j, t j * γ j) i)).toReal := by
  set r := ∑ j, γ j
  set s := ∑ j, t j * γ j
  have hrew : ∀ i, reward I i = r := fun i => by simp [reward, hγ, r]
  have hpay : ∀ i, payment I t i = s := fun i => by simp [payment, hγ, s]
  have hshare : ∀ i, principalShare I t i = r - s := fun i => by
    simp only [principalShare, hγ, r, s, sub_mul, one_mul, Finset.sum_sub_distrib]
  -- part (i)
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hint := integral_pi_negShift I.G (payment I t)
    (fun v => ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) v i)
  have hcp : ∀ c, contractedProfile I t c = fun j => payment I t j - c j := fun c => rfl
  simp only [hcp]
  rw [← hint, show (Measure.pi fun j => (I.G j).map fun c => payment I t j - c) =
    Measure.pi (contractedLaw I t) from rfl]
  have hind : ∀ i, (fun v => vwmAlloc (contractedLaw I t) v i) =
      Set.indicator {w | vwmWins (contractedLaw I t) w i} (1 : (Fin n → ℝ) → ℝ) := by
    intro i; funext v
    simp only [vwmAlloc, Set.indicator]
    rfl
  rw [integral_finsetSum]
  swap
  · intro i _
    apply Integrable.const_mul
    rw [hind i]
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_vwmWins _ i)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hind i, integral_indicator_one (measurableSet_vwmWins _ i), hshare]
  congr 1
  -- translate the product law
  have hlaw : contractedLaw I t = fun j => (contribLaw I j).map fun w => w + (s - r) := by
    funext j; rw [contractedLaw_eq_map, hpay, hrew]
  have hpi : Measure.pi (contractedLaw I t) =
      (Measure.pi fun j => contribLaw I j).map fun w j => w j + (s - r) := by
    rw [hlaw]
    exact (Measure.pi_map_pi (f := fun _ w => w + (s - r)) (fun j => by fun_prop)).symm
  rw [hpi, Measure.real, Measure.map_apply (by fun_prop) (measurableSet_vwmWins _ i)]
  congr 2
  ext w
  simp only [mem_preimage, mem_setOf_eq, vwmWins, winSet, hlaw, mem_vvDomain_map_add,
    virtualValue_map_add, add_sub_cancel_right]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, fun j hj => by have := h3 j hj; linarith,
      fun j hji hj => by have := h4 j hji hj; linarith⟩

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem density_nonneg (μ : Measure ℝ) (z : ℝ) : 0 ≤ density μ z := by
  unfold density
  exact ((cdf μ).mono.monotoneOn _).derivWithin_nonneg

theorem virtualValue_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    virtualValue μ z ≤ z := by
  unfold virtualValue
  have h1 : 0 ≤ 1 - cdf μ z := sub_nonneg.2 (cdf_le_one μ z)
  have := div_nonneg h1 (density_nonneg μ z)
  linarith

theorem support_subset_Iic (μ : Measure ℝ) {r : ℝ} (hr : μ (Ioi r) = 0) :
    μ.support ⊆ Iic r := by
  apply Measure.support_subset_of_isClosed isClosed_Iic
  rw [mem_ae_iff, compl_Iic]; exact hr

theorem measure_Ioi_eq_zero_of_upper (μ : Measure ℝ) {b : ℝ} (hb : ∀ y ∈ μ.support, y ≤ b) :
    μ (Ioi b) = 0 := by
  apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
  intro y hy hys
  exact absurd (hb y hys) (not_le.2 hy)

theorem cdf_eq_one_of_upper (μ : Measure ℝ) [IsProbabilityMeasure μ] {b : ℝ}
    (hb : ∀ y ∈ μ.support, y ≤ b) : cdf μ b = 1 := by
  rw [cdf_eq_real, Measure.real, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    measure_Ioi_eq_zero_of_upper μ hb]
  simp

/-- The top of the support of a law satisfying Assumption 2.3 and carried by `(-∞, r]`. -/
theorem exists_top (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) :
    ∃ b ∈ μ.support, (∀ y ∈ μ.support, y ≤ b) ∧ cdf μ b = 1 ∧ 0 < b := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddAbove μ.support := ⟨r, fun y hy => support_subset_Iic μ hr hy⟩
  set b := sSup μ.support
  have hb : b ∈ μ.support := Measure.isClosed_support.csSup_mem hne hbdd
  have hub : ∀ y ∈ μ.support, y ≤ b := fun y hy => le_csSup hbdd hy
  refine ⟨b, hb, hub, cdf_eq_one_of_upper μ hub, ?_⟩
  have hpos : 0 < μ (Ioi 0) := by
    have h0 := hμ.nondegenerate
    rw [cdf_eq_real, Measure.real] at h0
    have : μ (Iic 0) ≠ 1 := by
      intro h; rw [h] at h0; simp at h0
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic]
    have hle : μ (Iic 0) ≤ 1 := prob_le_one
    exact tsub_pos_of_lt (lt_of_le_of_ne hle this)
  obtain ⟨y, hy0, hys⟩ := Measure.nonempty_inter_support_of_pos hpos
  exact lt_of_lt_of_le hy0 (hub y hys)

theorem top_mem_vvDomain (μ : Measure ℝ) {b : ℝ} (hb : b ∈ μ.support) (hb1 : cdf μ b = 1) :
    b ∈ vvDomain μ := ⟨hb, Or.inl hb1⟩

theorem virtualValue_top (μ : Measure ℝ) {b : ℝ} (hb1 : cdf μ b = 1) :
    virtualValue μ b = b := by
  simp [virtualValue, hb1]

/-- Below the top of the support, the CDF is `< 1`. -/
theorem cdf_lt_one_of_lt_top (μ : Measure ℝ) [IsProbabilityMeasure μ] {b y : ℝ}
    (hb : b ∈ μ.support) (hyb : y < b) : cdf μ y < 1 := by
  have hpos : 0 < μ (Ioi y) :=
    (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hyb)
  rw [cdf_eq_real, Measure.real, ← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi]
  have hne : μ (Ioi y) ≠ ⊤ := measure_ne_top _ _
  have h1 : (1 - μ (Ioi y)) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have h2 : (1 - μ (Ioi y)).toReal < (1 : ENNReal).toReal :=
    (ENNReal.toReal_lt_toReal (by simp) ENNReal.one_ne_top).2 h1
  simpa using h2

/-- No atom strictly below the top of the support. -/
theorem measure_singleton_of_lt_top (μ : Measure ℝ) (hμ : Assumption23 μ) {b y : ℝ}
    (hb : b ∈ μ.support) (hyb : y < b) : μ {y} = 0 := by
  by_contra h
  exact absurd (hμ.atom_right y h b hb) (not_le.2 hyb)

/-- Almost every point is in `vvDomain`. -/
theorem ae_vvDomain (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) : μ (vvDomain μ)ᶜ = 0 := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hr
  -- complement ⊆ supportᶜ ∪ (support \ vvDomain), the latter has at most one point z0
  by_cases hex : ∃ z0 ∈ μ.support, z0 ∉ vvDomain μ
  · obtain ⟨z0, hz0, hz0v⟩ := hex
    have hsub : (vvDomain μ)ᶜ ⊆ μ.supportᶜ ∪ {z0} := by
      intro z hz
      by_cases hzs : z ∈ μ.support
      · right
        have h1 := hμ.regular.2 z hzs hz z0 hz0
        have h2 := hμ.regular.2 z0 hz0 hz0v z hzs
        simp [le_antisymm h1 h2]
      · left; exact hzs
    apply measure_mono_null hsub
    rw [measure_union_null_iff]
    refine ⟨Measure.measure_compl_support, ?_⟩
    by_contra h
    -- an atom at z0: then z0 is the top, cdf = 1, contradiction
    have hz0top : ∀ y ∈ μ.support, y ≤ z0 := hμ.atom_right z0 h
    exact hz0v ⟨hz0, Or.inl (cdf_eq_one_of_upper μ hz0top)⟩
  · push_neg at hex
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro z hz hzs
    exact hz (hex z hzs)

/-- An interior point of the support below the top has positive density. -/
theorem mem_interior_support (μ : Measure ℝ) (hμ : Assumption23 μ) {y1 y y2 : ℝ}
    (h1 : y1 ∈ μ.support) (h2 : y2 ∈ μ.support) (hy1 : y1 < y) (hy2 : y < y2) :
    y ∈ interior μ.support := by
  have hIcc : Icc y1 y2 ⊆ μ.support := hμ.support_ordConnected.out h1 h2
  exact interior_mono hIcc (by rw [interior_Icc]; exact ⟨hy1, hy2⟩)

theorem density_pos_of_between (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    {y1 y b : ℝ} (h1 : y1 ∈ μ.support) (hb : b ∈ μ.support) (hy : y ∈ μ.support)
    (hy1 : y1 < y) (hyb : y < b) : 0 < density μ y := by
  rcases (density_nonneg μ y).lt_or_eq with h | h
  · exact h
  · exfalso
    have hnot : y ∉ vvDomain μ := by
      rintro ⟨_, hc | hd⟩
      · exact absurd hc (cdf_lt_one_of_lt_top μ hb hyb).ne
      · linarith
    exact absurd (hμ.regular.2 y hy hnot y1 h1) (not_le.2 hy1)

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

theorem contribLaw_Ioi {n m : ℕ} (I : Instance n m) (i : Fin n) :
    contribLaw I i (Ioi (reward I i)) = 0 := by
  unfold contribLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply measure_mono_null _ (I.G_nonneg i)
  intro c hc
  simp only [mem_preimage, mem_Ioi] at hc
  simp only [mem_Iio]; linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n m : ℕ}

theorem vwmWins_unique (laws : Fin n → Measure ℝ) (v : Fin n → ℝ) {i k : Fin n}
    (hi : vwmWins laws v i) (hk : vwmWins laws v k) : i = k := by
  by_contra hik
  obtain ⟨hi1, _, hi3, hi4⟩ := hi
  obtain ⟨hk1, _, hk3, hk4⟩ := hk
  rcases lt_or_gt_of_ne hik with h | h
  · have := hk4 i h hi1; have := hi3 k hk1; linarith
  · have := hi4 k h hk1; have := hk3 i hi1; linarith

theorem principalShare_eq (I : Instance n m) (t : Fin m → ℝ) (i : Fin n) :
    principalShare I t i = reward I i - payment I t i := by
  simp only [principalShare, reward, payment, sub_mul, one_mul, Finset.sum_sub_distrib]

theorem ae_costs_nonneg (I : Instance n m) :
    ∀ᵐ c ∂(Measure.pi I.G), ∀ i, 0 ≤ c i := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ x ∂(I.G i), 0 ≤ x := by
    rw [ae_iff]
    have e : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp
    rw [e]; exact I.G_nonneg i
  exact (measurePreserving_eval I.G i).quasiMeasurePreserving.ae h

theorem measurable_vwmAlloc (laws : Fin n → Measure ℝ) (i : Fin n) :
    Measurable fun v => vwmAlloc laws v i := by
  classical
  have : (fun v => vwmAlloc laws v i) = fun v => if vwmWins laws v i then (1 : ℝ) else 0 := by
    funext v; simp only [vwmAlloc]
  rw [this]
  exact Measurable.ite (measurableSet_vwmWins laws i) measurable_const measurable_const

theorem measurable_sbInt (μ : Measure ℝ) :
    Measurable fun w : Fin n → ℝ => max (⨆ i, virtualValue μ (w i)) 0 :=
  (Measurable.iSup fun i => (measurable_virtualValue μ).comp (measurable_pi_apply i)).max
    measurable_const

theorem measurable_fbInt :
    Measurable fun w : Fin n → ℝ => max (⨆ i, w i) 0 :=
  (Measurable.iSup fun i => measurable_pi_apply i).max measurable_const

/-- The second-best benchmark as an integral over costs. -/
theorem secondBest_eq_cost (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ) (f : (Fin n → ℝ) → ℝ) :
    ∫ w, f w ∂(Measure.pi fun _ : Fin n => μ) = ∫ c, f (fun j => r - c j) ∂(Measure.pi I.G) := by
  have hpi : (Measure.pi fun _ : Fin n => μ) = Measure.pi fun j => (I.G j).map fun c => r - c := by
    congr 1; funext j; rw [← hF j]; simp only [contribLaw, hrew]
  rw [hpi]
  exact integral_pi_negShift I.G (fun _ => r) f

/-- `U(t) ≤ U_sb` for every `t`, when all agents share the reward `r` and the law `μ`. -/
theorem utility_le_secondBest (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ)
    (t : Fin m → ℝ) : principalUtility I t ≤ secondBest μ n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hlaw : ∀ i, contractedLaw I t i = μ.map fun w => w + (payment I t i - r) := by
    intro i; rw [contractedLaw_eq_map, hF, hrew]
  unfold secondBest
  rw [secondBest_eq_cost I μ r hrew hF]
  simp only [principalUtility, principalUtilityOf, optMech, costLaw]
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hrew] at this
  apply integral_mono_ae
  · apply integrable_finset_sum
    intro i _
    apply Integrable.const_mul
    apply Integrable.of_bound (C := 1)
    · exact ((measurable_vwmAlloc _ i).comp
        (show Measurable fun c : Fin n → ℝ => contractedProfile I t c by
          unfold contractedProfile; fun_prop)).aestronglyMeasurable
    · refine Eventually.of_forall fun c => ?_
      classical
      simp only [Function.comp, vwmAlloc]
      split_ifs <;> simp
  · apply Integrable.of_bound (C := max r 0)
    · exact (measurable_sbInt μ |>.comp (by fun_prop :
        Measurable fun c : Fin n → ℝ => fun j => r - c j)).aestronglyMeasurable
    · filter_upwards [ae_costs_nonneg I] with c hc
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      apply max_le_max_right
      apply ciSup_le
      intro i
      have := virtualValue_le μ (r - c i)
      linarith [hc i]
  · refine Eventually.of_forall fun c => ?_
    classical
    show ∑ i, principalShare I t i * vwmAlloc (contractedLaw I t) (contractedProfile I t c) i ≤
      max (⨆ i, virtualValue μ (r - c i)) 0
    by_cases h : ∃ i, vwmWins (contractedLaw I t) (contractedProfile I t c) i
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp only [vwmAlloc, if_pos hi, mul_one, principalShare_eq, hrew]
        obtain ⟨h1, h2, _, _⟩ := hi
        rw [hlaw i, virtualValue_map_add] at h2
        simp only [contractedProfile] at h2
        have h3 : r - payment I t i ≤ virtualValue μ (r - c i) := by
          have e : payment I t i - c i - (payment I t i - r) = r - c i := by ring
          rw [e] at h2; linarith
        calc r - payment I t i ≤ virtualValue μ (r - c i) := h3
          _ ≤ ⨆ j, virtualValue μ (r - c j) :=
            le_ciSup (Finite.bddAbove_range fun j => virtualValue μ (r - c j)) i
          _ ≤ _ := le_max_left _ _
      · intro k _ hki
        have : ¬ vwmWins (contractedLaw I t) (contractedProfile I t c) k := fun hk =>
          hki (vwmWins_unique _ _ hk hi)
        simp [vwmAlloc, this]
      · simp
    · push Not at h
      have : ∀ i, vwmAlloc (contractedLaw I t) (contractedProfile I t c) i = 0 := fun i => by
        simp [vwmAlloc, h i]
      simp only [this, mul_zero, Finset.sum_const_zero]
      exact le_max_right _ _

/-- `U_sb ≤ U_fb`. -/
theorem secondBest_le_firstBest (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ)
    (hn : 0 < n) (hμr : μ (Ioi r) = 0) : secondBest μ n ≤ firstBest μ n := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae : ∀ᵐ w ∂(Measure.pi fun _ : Fin n => μ), ∀ i, w i ≤ r := by
    rw [ae_all_iff]; intro i
    have h : ∀ᵐ x ∂μ, x ≤ r := by
      rw [ae_iff]
      have e : {a : ℝ | ¬ a ≤ r} = Ioi r := by ext a; simp
      rw [e]; exact hμr
    exact (measurePreserving_eval (fun _ : Fin n => μ) i).quasiMeasurePreserving.ae h
  unfold secondBest firstBest
  apply integral_mono_ae
  · apply Integrable.of_bound (C := max r 0) (measurable_sbInt μ).aestronglyMeasurable
    filter_upwards [hae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le_max_right
    exact ciSup_le fun i => (virtualValue_le μ (w i)).trans (hw i)
  · apply Integrable.of_bound (C := max r 0) measurable_fbInt.aestronglyMeasurable
    filter_upwards [hae] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le_max_right _ (ciSup_le hw)
  · refine Eventually.of_forall fun w => max_le_max_right _ ?_
    exact ciSup_mono (Finite.bddAbove_range _) fun i => virtualValue_le μ (w i)

/-- `U* ≤ U_sb`, and `U(t) ≤ U*` for every contract `t`. -/
theorem optimalPayoff_le_secondBest (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ) :
    optimalPayoff I ≤ secondBest μ n := by
  refine csSup_le ?_ ?_
  · exact ⟨principalUtility I 0, 0, fun _ => le_rfl, rfl⟩
  rintro _ ⟨t, _, rfl⟩
  exact utility_le_secondBest I μ r hn hrew hF t

theorem utility_le_optimalPayoff (I : Instance n m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r : ℝ) (hn : 0 < n) (hrew : ∀ i, reward I i = r) (hF : ∀ i, contribLaw I i = μ)
    (t : Fin m → ℝ) (ht : IsContract t) : principalUtility I t ≤ optimalPayoff I :=
  le_csSup ⟨secondBest μ n, by rintro _ ⟨s, _, rfl⟩; exact utility_le_secondBest I μ r hn hrew hF s⟩
    ⟨t, ht, rfl⟩

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner

theorem solution {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hn : 0 < n) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) :
    optimalPayoff I ≤ secondBest μ n ∧ secondBest μ n ≤ firstBest μ n := by
  refine ⟨CMDAux.optimalPayoff_le_secondBest I μ r hn hr hF, ?_⟩
  have hμr : μ (Ioi r) = 0 := by
    have := CMDAux.contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hr] at this
  exact CMDAux.secondBest_le_firstBest μ r hn hμr
