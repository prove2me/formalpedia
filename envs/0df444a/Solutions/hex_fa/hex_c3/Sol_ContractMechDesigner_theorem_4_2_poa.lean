-- Prove2me | solution 1 for ContractMechDesigner.theorem_4_2_poa
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:57:00.856009+00:00
-- url     : https://prove2.me/submissions/b2b824d8-d5fe-4135-85a7-489b84895152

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

theorem survival_eq_of_no_atom (μ : Measure ℝ) [IsProbabilityMeasure μ] {y : ℝ}
    (hy : μ {y} = 0) : survival μ y = 1 - cdf μ y := by
  unfold survival
  rw [cdf_eq_real, Measure.real]
  have h1 : μ (Ici y) = μ (Ioi y) := by
    rw [← Ioi_union_left, measure_union (by simp) (measurableSet_singleton y), hy, add_zero]
  rw [h1, ← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

/-- `y ↦ Pr[v ≥ y]` is left-continuous. -/
theorem tendsto_survival_left (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℝ) :
    Tendsto (survival μ) (𝓝[<] y) (𝓝 (survival μ y)) := by
  have h1 := tendsto_measure_biInter_gt (μ := μ) (s := fun u => Ici (-u)) (a := -y)
    (fun u _ => measurableSet_Ici.nullMeasurableSet)
    (fun i j _ hij => Ici_subset_Ici.2 (by linarith))
    ⟨-y + 1, by linarith, measure_ne_top _ _⟩
  have hI : ⋂ u > -y, Ici (-u) = Ici y := by
    ext z
    simp only [mem_iInter, mem_Ici, gt_iff_lt]
    constructor
    · intro h
      by_contra hz
      push Not at hz
      have := h (-((z + y) / 2)) (by linarith)
      linarith
    · intro hz u hu; linarith
  rw [hI] at h1
  have h2 := h1.comp (tendsto_neg_nhdsLT (a := y))
  have h3 : Tendsto (fun y' => μ (Ici y')) (𝓝[<] y) (𝓝 (μ (Ici y))) := by
    refine h2.congr fun y' => ?_
    simp
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3

theorem cdf_continuousAt_interior (μ : Measure ℝ) (hμ : Assumption23 μ) {y : ℝ}
    (hy : y ∈ interior μ.support) : ContinuousAt (cdf μ) y := by
  rw [continuousAt_iff_continuous_left_right]
  obtain ⟨⟨d, hd⟩, _⟩ := hμ.differentiable y hy
  exact ⟨hd.continuousWithinAt, (cdf μ).right_continuous y⟩

/-- Right derivative of `R̃(y) = (y - x)(1 - F(y))` at interior points. -/
theorem hasDerivWithinAt_rev (μ : Measure ℝ) (hμ : Assumption23 μ) (x : ℝ) {y : ℝ}
    (hy : y ∈ interior μ.support) :
    HasDerivWithinAt (fun y => (y - x) * (1 - cdf μ y))
      ((1 - cdf μ y) - (y - x) * density μ y) (Ici y) y := by
  have hF := (hμ.differentiable y hy).2
  have h1 : HasDerivWithinAt (fun y => y - x) 1 (Ici y) y := (hasDerivWithinAt_id y _).sub_const x
  have h2 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y := hF.const_sub 1
  have := h1.mul h2
  refine this.congr_deriv ?_
  ring

/-- Claim C: if `z ∈ vvDomain μ` and `x = ϕ(z)`, then `z` maximizes `y ↦ (y − x)·Pr[v ≥ y]` over the
support. -/
theorem revenue_shift_max (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ)
    {r : ℝ} (hr : μ (Ioi r) = 0) {z : ℝ} (hz : z ∈ vvDomain μ) {y : ℝ} (hy : y ∈ μ.support) :
    (y - virtualValue μ z) * survival μ y ≤ (z - virtualValue μ z) * survival μ z := by
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hr
  set x := virtualValue μ z with hxdef
  obtain ⟨hzs, hzdom⟩ := hz
  by_cases hz1 : cdf μ z = 1
  · -- z is the top
    have hx : x = z := by rw [hxdef, virtualValue_top μ hz1]
    have hyz : y ≤ z := by
      by_contra hwz
      push Not at hwz
      exact absurd hz1 (cdf_lt_one_of_lt_top μ hy hwz).ne
    rw [hx, sub_self, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
  · have hzd : 0 < density μ z := hzdom.resolve_left hz1
    have hzb : z < b := lt_of_le_of_ne (hub z hzs) (fun h => hz1 (h ▸ hb1))
    have hzv : z ∈ vvDomain μ := ⟨hzs, Or.inr hzd⟩
    set R : ℝ → ℝ := fun t => (t - x) * (1 - cdf μ t) with hR
    set D : ℝ → ℝ := fun t => (1 - cdf μ t) - (t - x) * density μ t with hD
    -- interior points between a support point and the top
    have hint : ∀ {y1 t : ℝ}, y1 ∈ μ.support → y1 < t → t < b →
        t ∈ interior μ.support ∧ t ∈ vvDomain μ ∧ 0 < density μ t := by
      intro y1 t h1 h1t htb
      have hti := mem_interior_support μ hμ h1 hb h1t htb
      have hts : t ∈ μ.support := interior_subset hti
      have hd := density_pos_of_between μ hμ h1 hb hts h1t htb
      exact ⟨hti, ⟨hts, Or.inr hd⟩, hd⟩
    have hDsign : ∀ t, 0 < density μ t → D t = density μ t * (x - virtualValue μ t) := by
      intro t ht
      simp only [hD, virtualValue]
      field_simp
      ring
    have hRcont : ∀ {y1 t : ℝ}, y1 ∈ μ.support → y1 < t → t < b → ContinuousAt R t := by
      intro y1 t h1 h1t htb
      have hc := cdf_continuousAt_interior μ hμ (hint h1 h1t htb).1
      exact (continuousAt_id.sub continuousAt_const).mul (continuousAt_const.sub hc)
    have hRright : ∀ t, Tendsto R (𝓝[>] t) (𝓝 (R t)) := by
      intro t
      have hc : ContinuousWithinAt (cdf μ) (Ioi t) t :=
        ((cdf μ).right_continuous t).mono Ioi_subset_Ici_self
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul
        (continuousWithinAt_const.sub hc)).tendsto
    have hmono := hμ.regular.1
    -- decreasing after z
    have hdec : ∀ y' ∈ Ioo z b, R y' ≤ R z := by
      rintro y' ⟨hzy', hy'b⟩
      have key : ∀ c ∈ Ioo z y', R y' ≤ R c := by
        rintro c ⟨hzc, hcy'⟩
        have hcont : ContinuousOn R (Icc c y') := fun t ht =>
          (hRcont hzs (lt_of_lt_of_le hzc ht.1) (lt_of_le_of_lt ht.2 hy'b)).continuousWithinAt
        have := image_le_of_deriv_right_le_deriv_boundary (f := R) (f' := D) (a := c) (b := y')
          (B := fun _ => R c) (B' := fun _ => 0) hcont
          (fun t ht => hasDerivWithinAt_rev μ hμ x
            (hint hzs (lt_of_lt_of_le hzc ht.1) (lt_trans ht.2 hy'b)).1)
          le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
          (fun t ht => by
            obtain ⟨_, htv, htd⟩ := hint hzs (lt_of_lt_of_le hzc ht.1) (lt_trans ht.2 hy'b)
            rw [hDsign t htd]
            have : x ≤ virtualValue μ t := hmono hzv htv (by linarith [ht.1])
            exact mul_nonpos_of_nonneg_of_nonpos htd.le (by linarith))
          (right_mem_Icc.2 hcy'.le)
        exact this
      apply ge_of_tendsto (hRright z)
      filter_upwards [Ioo_mem_nhdsGT hzy'] with c hc
      exact key c hc
    -- increasing before z
    have hinc : ∀ y ∈ μ.support, y < z → R y ≤ R z := by
      intro y hys hyz
      have key1 : ∀ y' ∈ Ioo y z, R y' ≤ R z := by
        rintro y' ⟨hyy', hy'z⟩
        have key : ∀ c ∈ Ioo y' z, R y' ≤ R c := by
          rintro c ⟨hy'c, hcz⟩
          have hcont : ContinuousOn (fun t => -R t) (Icc y' c) := fun t ht =>
            (hRcont hys (lt_of_lt_of_le hyy' ht.1)
              (by linarith [ht.2])).neg.continuousWithinAt
          have := image_le_of_deriv_right_le_deriv_boundary (f := fun t => -R t)
            (f' := fun t => -D t) (a := y') (b := c)
            (B := fun _ => -R y') (B' := fun _ => 0) hcont
            (fun t ht => (hasDerivWithinAt_rev μ hμ x
              (hint hys (lt_of_lt_of_le hyy' ht.1) (by linarith [ht.2])).1).neg)
            le_rfl continuousOn_const (fun t _ => hasDerivWithinAt_const _ _ _)
            (fun t ht => by
              obtain ⟨_, htv, htd⟩ := hint hys (lt_of_lt_of_le hyy' ht.1) (by linarith [ht.2])
              rw [hDsign t htd]
              have : virtualValue μ t ≤ x := hmono htv hzv (by linarith [ht.2])
              have := mul_nonneg htd.le (sub_nonneg.2 this)
              linarith)
            (right_mem_Icc.2 hy'c.le)
          linarith
        have hcz : Tendsto R (𝓝[<] z) (𝓝 (R z)) :=
          (hRcont hys hyz hzb).tendsto.mono_left nhdsWithin_le_nhds
        apply ge_of_tendsto hcz
        filter_upwards [Ioo_mem_nhdsLT hy'z] with c hc
        exact key c hc
      apply le_of_tendsto (hRright y)
      filter_upwards [Ioo_mem_nhdsGT hyz] with c hc
      exact key1 c hc
    have hsurv : ∀ t ∈ μ.support, t < b → survival μ t = 1 - cdf μ t := fun t _ htb =>
      survival_eq_of_no_atom μ (measure_singleton_of_lt_top μ hμ hb htb)
    rw [hsurv z hzs hzb]
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · rw [hsurv y hy (lt_trans hyz hzb)]; exact hinc y hy hyz
    · rw [hsurv y hy hzb]
    · rcases (hub y hy).lt_or_eq with hyb | hyb
      · rw [hsurv y hy hyb]; exact hdec y ⟨hzy, hyb⟩
      · -- y = b: left limit
        subst hyb
        have ht : Tendsto (fun t => (t - x) * survival μ t) (𝓝[<] y) (𝓝 ((y - x) * survival μ y)) :=
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).sub tendsto_const_nhds).mul
            (tendsto_survival_left μ y)
        apply le_of_tendsto ht
        filter_upwards [Ioo_mem_nhdsLT hzy] with c hc
        rw [hsurv c (by
          rcases hμ.support_ordConnected.out hzs hy ⟨hc.1.le, hc.2.le⟩ with h
          exact h) hc.2]
        exact hdec c hc

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

/-- Mean value inequality from right derivatives on the open interval. -/
theorem rd_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivWithinAt f (f' y) (Ici y) y) (hC : ∀ y ∈ Ioo a b, f' y ≤ C) :
    f b - f a ≤ C * (b - a) := by
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  have key : ∀ a' ∈ Ioo a b, f b ≤ f a' + C * (b - a') := by
    intro a' ha'
    have hB : ∀ y, HasDerivWithinAt (fun y => f a' + C * (y - a')) C (Ici y) y := fun y =>
      ((((hasDerivWithinAt_id y (Ici y)).sub_const a').const_mul C).const_add (f a')).congr_deriv
        (by simp)
    have := image_le_of_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := a') (b := b)
      (hc.mono (Icc_subset_Icc ha'.1.le le_rfl))
      (fun y hy => hd y ⟨ha'.1.trans_le hy.1, hy.2⟩)
      (B := fun y => f a' + C * (y - a')) (B' := fun _ => C) (by simp)
      (by fun_prop) (fun y _ => hB y)
      (fun y hy => hC y ⟨ha'.1.trans_le hy.1, hy.2⟩)
    exact this ⟨ha'.2.le, le_rfl⟩
  have h1 : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
    have := (hc a ⟨le_rfl, hab⟩).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsGT h] at this
  have h2 : Tendsto (fun a' => C * (b - a')) (𝓝[>] a) (𝓝 (C * (b - a))) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).tendsto a).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto (h1.add h2) (eventually_of_mem (Ioo_mem_nhdsGT h) key)
  linarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- On `[x, b)` (no atoms there) the survival function is `1 − F`. -/
theorem survival_eq_below_top (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support) (hyb : y < b) :
    survival μ y = 1 - cdf μ y :=
  survival_eq_of_no_atom μ (measure_singleton_of_lt_top μ hμ hb hyb)

/-- Exponential lower bound on the survival function from an upper bound `K` on the hazard rate,
in the case where some point of the support lies at or below `x`. -/
theorem survival_ge_of_hazard_aux (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z K : ℝ} (hx : ∃ y1 ∈ μ.support, y1 ≤ x) (hxz : x ≤ z) (hzb : z ≤ b)
    (hh : ∀ y ∈ Ioo x z, hazardRate μ y ≤ K) :
    survival μ x * Real.exp (-(K * (z - x))) ≤ survival μ z := by
  obtain ⟨y1, hy1, hy1x⟩ := hx
  rcases hxz.eq_or_lt with hxz' | hxz'
  · subst hxz'; simp
  have hint : ∀ y ∈ Ioo x z, y ∈ interior μ.support := fun y hy =>
    mem_interior_support μ hμ hy1 hb (hy1x.trans_lt hy.1) (hy.2.trans_le hzb)
  set Φ := fun y => -(survival μ y * Real.exp (K * (y - x))) with hΦ
  -- continuity
  have hcS : ContinuousOn (survival μ) (Icc x z) := by
    intro y hy
    rcases hy.2.lt_or_eq with hyz | hyz
    · have hEq : survival μ =ᶠ[𝓝[Icc x z] y] fun y => 1 - cdf μ y := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyz)] with y' hy'
        exact survival_eq_below_top μ hμ hb (lt_of_lt_of_le hy' hzb)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
        (survival_eq_below_top μ hμ hb (hyz.trans_le hzb))
      refine continuousWithinAt_const.sub ?_
      rcases hy.1.lt_or_eq with hxy | hxy
      · exact (cdf_continuousAt_interior μ hμ (hint y ⟨hxy, hyz⟩)).continuousWithinAt
      · subst hxy
        exact ((cdf μ).right_continuous _).mono fun u hu => hu.1
    · subst hyz
      have : ContinuousWithinAt (survival μ) (Iio y) y := tendsto_survival_left μ y
      rw [continuousWithinAt_Iio_iff_Iic] at this
      exact this.mono fun u hu => hu.2
  have hcΦ : ContinuousOn Φ (Icc x z) :=
    (hcS.mul ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn)).neg
  -- right derivative
  have hd : ∀ y ∈ Ioo x z, HasDerivWithinAt Φ
      (-((-density μ y) * Real.exp (K * (y - x)) +
        survival μ y * (Real.exp (K * (y - x)) * K))) (Ici y) y := by
    intro y hy
    have hyb : y < b := hy.2.trans_le hzb
    have hF := (hμ.differentiable y (hint y hy)).2
    have hS : HasDerivWithinAt (survival μ) (-density μ y) (Ici y) y := by
      have h0 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y :=
        hF.const_sub 1
      refine h0.congr_of_eventuallyEq ?_ (survival_eq_below_top μ hμ hb hyb)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyb)] with y' hy'
      exact survival_eq_below_top μ hμ hb hy'
    have hE : HasDerivWithinAt (fun y => Real.exp (K * (y - x))) (Real.exp (K * (y - x)) * K)
        (Ici y) y := by
      have := (((hasDerivAt_id y).sub_const x).const_mul K).exp
      simpa using this.hasDerivWithinAt
    exact (hS.mul hE).neg
  have hbound : ∀ y ∈ Ioo x z, -((-density μ y) * Real.exp (K * (y - x)) +
        survival μ y * (Real.exp (K * (y - x)) * K)) ≤ 0 := by
    intro y hy
    have hyb : y < b := hy.2.trans_le hzb
    have hcdf := cdf_lt_one_of_lt_top μ hb hyb
    have hpos : 0 < 1 - cdf μ y := by linarith
    have hhz := hh y hy
    rw [hazardRate, div_le_iff₀ hpos] at hhz
    rw [survival_eq_below_top μ hμ hb hyb]
    have he := Real.exp_pos (K * (y - x))
    nlinarith
  have := rd_le hxz'.le hcΦ hd hbound
  simp only [hΦ, sub_self, mul_zero, Real.exp_zero, mul_one, zero_mul] at this
  have hexp : Real.exp (K * (z - x)) * Real.exp (-(K * (z - x))) = 1 := by
    rw [← Real.exp_add]; simp
  have hS0 : 0 ≤ survival μ z := ENNReal.toReal_nonneg
  have h2 : survival μ x ≤ survival μ z * Real.exp (K * (z - x)) := by linarith
  calc survival μ x * Real.exp (-(K * (z - x)))
      ≤ survival μ z * Real.exp (K * (z - x)) * Real.exp (-(K * (z - x))) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = survival μ z := by rw [mul_assoc, hexp, mul_one]

theorem survival_antitone : Antitone (survival μ) := fun _ _ h =>
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.2 h))

theorem survival_le_one (y : ℝ) : survival μ y ≤ 1 := by
  unfold survival
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Exponential lower bound on the survival function from a hazard-rate bound. -/
theorem survival_ge_of_hazard (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z K : ℝ} (hK : 0 ≤ K) (hxz : x ≤ z) (hzb : z ≤ b)
    (hh : ∀ y ∈ Ioo x z, y ∈ μ.support → hazardRate μ y ≤ K) :
    survival μ x * Real.exp (-(K * (z - x))) ≤ survival μ z := by
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ x
  · obtain ⟨y1, hy1, hy1x⟩ := hx
    refine survival_ge_of_hazard_aux μ hμ hb ⟨y1, hy1, hy1x⟩ hxz hzb fun y hy => hh y hy ?_
    exact hμ.support_ordConnected.out hy1 hb ⟨hy1x.trans hy.1.le, (hy.2.trans_le hzb).le⟩
  push Not at hx
  -- every support point is `> x`; let `a0` be the bottom of the support
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨x, fun y hy => (hx y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hxa0 : x ≤ a0 := le_csInf hne fun y hy => (hx y hy).le
  have hSa0 : survival μ a0 = 1 := by
    unfold survival
    have hc : μ (Iio a0) = 0 := by
      apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
      intro y hy hys
      exact absurd (csInf_le hbdd hys) (not_le.2 hy)
    have : μ (Ici a0) = 1 := by
      rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hc, tsub_zero]
    simp [this]
  have hSx : survival μ x = 1 := by
    have h1 := survival_antitone μ hxa0
    have h2 := survival_le_one μ x
    linarith
  rcases le_or_gt z a0 with hza | hza
  · have h1 : survival μ z = 1 := by
      have := survival_antitone μ hza
      have h2 := survival_le_one μ z
      linarith
    rw [h1, hSx, one_mul]
    rw [Real.exp_le_one_iff]
    have : 0 ≤ K * (z - x) := mul_nonneg hK (by linarith)
    linarith
  · have h := survival_ge_of_hazard_aux μ hμ hb (x := a0) (z := z) (K := K) ⟨a0, ha0, le_rfl⟩
      hza.le hzb fun y hy => hh y ⟨hxa0.trans_lt hy.1, hy.2⟩
        (hμ.support_ordConnected.out ha0 hb ⟨hy.1.le, (hy.2.trans_le hzb).le⟩)
    rw [hSa0, one_mul] at h
    rw [hSx, one_mul]
    refine le_trans (Real.exp_le_exp.2 ?_) h
    have : K * (z - a0) ≤ K * (z - x) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith

/-- Below the smallest point `z` with virtual value `≥ x`, the hazard rate is at most
`1/(z − x)` (MHR). -/
theorem hazard_le_of_min (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z y : ℝ} (hxy : x < y) (hyz : y < z) (hzb : z ≤ b) (hy : y ∈ μ.support)
    (hmin : ∀ y' ∈ vvDomain μ, x ≤ virtualValue μ y' → z ≤ y') :
    hazardRate μ y ≤ 1 / (z - x) := by
  by_contra H
  push Not at H
  have hzx : 0 < z - x := by linarith
  have hpos : 0 < hazardRate μ y := lt_trans (by positivity) H
  set c := x + 1 / hazardRate μ y
  have hc : c < z := by
    have : 1 / hazardRate μ y < z - x := by
      rw [div_lt_iff₀ hpos]; rw [div_lt_iff₀ hzx] at H; linarith
    simp only [c]; linarith
  set y' := (max y c + z) / 2
  have hy'1 : y < y' := by have := le_max_left y c; simp only [y']; linarith
  have hy'2 : y' < z := by have := max_lt hyz hc; simp only [y']; linarith
  have hy'c : c < y' := by have := le_max_right y c; simp only [y']; linarith
  have hy'b : y' < b := hy'2.trans_le hzb
  have hy's : y' ∈ μ.support := hμ.support_ordConnected.out hy hb ⟨hy'1.le, hy'b.le⟩
  have hd : 0 < density μ y' := density_pos_of_between μ hμ hy hb hy's hy'1 hy'b
  have hvv : y' ∈ vvDomain μ := ⟨hy's, Or.inr hd⟩
  have hϕ : virtualValue μ y' < x := by
    by_contra h'; push Not at h'
    exact absurd (hmin y' hvv h') (not_le.2 hy'2)
  have hmono : hazardRate μ y ≤ hazardRate μ y' :=
    hmhr ⟨hy, cdf_lt_one_of_lt_top μ hb (hyz.trans_le hzb)⟩
      ⟨hy's, cdf_lt_one_of_lt_top μ hb hy'b⟩ hy'1.le
  have h1 : (1 - cdf μ y') / density μ y' ≤ 1 / hazardRate μ y := by
    have : (1 - cdf μ y') / density μ y' = 1 / hazardRate μ y' := by
      simp [hazardRate]
    rw [this]
    exact one_div_le_one_div_of_le hpos hmono
  simp only [virtualValue] at hϕ
  simp only [c] at hy'c
  linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem survival_continuousOn (hμ : Assumption23 μ) {b : ℝ} (hb : b ∈ μ.support)
    {x z : ℝ} (hx : ∃ y1 ∈ μ.support, y1 ≤ x) (hzb : z ≤ b) :
    ContinuousOn (survival μ) (Icc x z) := by
  obtain ⟨y1, hy1, hy1x⟩ := hx
  intro y hy
  rcases hy.2.lt_or_eq with hyz | hyz
  · have hEq : survival μ =ᶠ[𝓝[Icc x z] y] fun y => 1 - cdf μ y := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyz)] with y' hy'
      exact survival_eq_below_top μ hμ hb (lt_of_lt_of_le hy' hzb)
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ hEq
      (survival_eq_below_top μ hμ hb (hyz.trans_le hzb))
    refine continuousWithinAt_const.sub ?_
    rcases hy.1.lt_or_eq with hxy | hxy
    · exact (cdf_continuousAt_interior μ hμ (mem_interior_support μ hμ hy1 hb
        (hy1x.trans_lt hxy) (hyz.trans_le hzb))).continuousWithinAt
    · subst hxy
      exact ((cdf μ).right_continuous _).mono fun u hu => hu.1
  · subst hyz
    have : ContinuousWithinAt (survival μ) (Iio y) y := tendsto_survival_left μ y
    rw [continuousWithinAt_Iio_iff_Iic] at this
    exact this.mono fun u hu => hu.2

theorem hasDerivWithinAt_survival (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support)
    (hy : y ∈ interior μ.support) (hyb : y < b) :
    HasDerivWithinAt (survival μ) (-density μ y) (Ici y) y := by
  have hF := (hμ.differentiable y hy).2
  have h0 : HasDerivWithinAt (fun y => 1 - cdf μ y) (-density μ y) (Ici y) y := hF.const_sub 1
  refine h0.congr_of_eventuallyEq ?_ (survival_eq_below_top μ hμ hb hyb)
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hyb)] with y' hy'
  exact survival_eq_below_top μ hμ hb hy'

theorem hazardRate_nonneg (y : ℝ) : 0 ≤ hazardRate μ y := by
  unfold hazardRate
  apply div_nonneg (density_nonneg μ y)
  have : cdf μ y ≤ 1 := cdf_le_one μ y
  linarith

theorem survival_pos_of_lt_top {b y : ℝ} (hb : b ∈ μ.support) (hyb : y < b) :
    0 < survival μ y := by
  unfold survival
  have hpos : 0 < μ (Ioi y) := (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hyb)
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono Ioi_subset_Ici_self)).ne'
    (measure_ne_top _ _)

/-- Right derivative of `L = −log S` at interior points below the top. -/
theorem hasDerivWithinAt_negLogSurv (hμ : Assumption23 μ) {b y : ℝ} (hb : b ∈ μ.support)
    (hy : y ∈ interior μ.support) (hyb : y < b) :
    HasDerivWithinAt (fun t => -Real.log (survival μ t)) (hazardRate μ y) (Ici y) y := by
  have hS := hasDerivWithinAt_survival μ hμ hb hy hyb
  have hpos := survival_pos_of_lt_top μ hb hyb
  have := (hS.log hpos.ne').neg
  refine this.congr_deriv ?_
  rw [survival_eq_below_top μ hμ hb hyb, hazardRate]
  ring

/-- Bottom of the support: below it the survival function is `1`. -/
theorem survival_eq_one_below {y : ℝ} (hy : ∀ y1 ∈ μ.support, y ≤ y1) : survival μ y = 1 := by
  unfold survival
  have hc : μ (Iio y) = 0 := by
    apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
    intro u hu hus
    exact absurd (hy u hus) (not_le.2 hu)
  have : μ (Ici y) = 1 := by
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, hc, tsub_zero]
  simp [this]

theorem density_eq_zero_below {u : ℝ} (hu : ∀ y1 ∈ μ.support, u < y1) : density μ u = 0 := by
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨u, fun y hy => (hu y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hua : u < a0 := hu a0 ha0
  have hzero : ∀ t < a0, cdf μ t = 0 := by
    intro t ht
    rw [cdf_eq_real, Measure.real]
    have : μ (Iic t) = 0 := by
      apply measure_mono_null _ (Measure.measure_compl_support (μ := μ))
      intro s hs hss
      exact absurd (csInf_le hbdd hss) (not_le.2 (lt_of_le_of_lt hs ht))
    simp [this]
  have hd : HasDerivWithinAt (cdf μ) 0 (Ici u) u := by
    have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Ici u) u := hasDerivWithinAt_const _ _ _
    refine h0.congr_of_eventuallyEq ?_ (hzero u hua)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hua)] with t ht
    exact hzero t ht
  exact hd.derivWithin (uniqueDiffWithinAt_Ici u)

/-- (G1) supporting-line inequality from the left endpoint. -/
theorem negLogSurv_G1 (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {u v : ℝ} (huv : u ≤ v) (hub : u < b) (hvb : v ≤ b) (hSv : 0 < survival μ v) :
    hazardRate μ u * (v - u) ≤ -Real.log (survival μ v) - -Real.log (survival μ u) := by
  have hSu : survival μ v ≤ survival μ u := survival_antitone μ huv
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ u
  · obtain ⟨y1, hy1, hy1u⟩ := hx
    have hus : u ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨hy1u, hub.le⟩
    have hint : ∀ t ∈ Ioo u v, t ∈ interior μ.support := fun t ht =>
      mem_interior_support μ hμ hy1 hb (hy1u.trans_lt ht.1) (ht.2.trans_le hvb)
    have hcS := survival_continuousOn μ hμ hb ⟨y1, hy1, hy1u⟩ hvb
    have hpos : ∀ t ∈ Icc u v, survival μ t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le hSv (survival_antitone μ ht.2)).ne'
    have hcL : ContinuousOn (fun t => hazardRate μ u * t - -Real.log (survival μ t)) (Icc u v) :=
      (continuousOn_const.mul continuousOn_id).sub (hcS.log hpos).neg
    have hd : ∀ t ∈ Ioo u v, HasDerivWithinAt
        (fun t => hazardRate μ u * t - -Real.log (survival μ t))
        (hazardRate μ u * 1 - hazardRate μ t) (Ici t) t := fun t ht =>
      ((hasDerivWithinAt_id t _).const_mul _).sub
        (hasDerivWithinAt_negLogSurv μ hμ hb (hint t ht) (ht.2.trans_le hvb))
    have hbd : ∀ t ∈ Ioo u v, hazardRate μ u * 1 - hazardRate μ t ≤ 0 := by
      intro t ht
      have htb : t < b := ht.2.trans_le hvb
      have hts : t ∈ μ.support := interior_subset (hint t ht)
      have := hmhr ⟨hus, cdf_lt_one_of_lt_top μ hb hub⟩ ⟨hts, cdf_lt_one_of_lt_top μ hb htb⟩
        ht.1.le
      linarith
    have := rd_le huv hcL hd hbd
    simp only [zero_mul] at this
    linarith
  · push Not at hx
    have hd0 := density_eq_zero_below μ hx
    have : hazardRate μ u = 0 := by simp [hazardRate, hd0]
    rw [this, zero_mul]
    have := Real.log_le_log hSv hSu
    linarith

/-- (G2) supporting-line inequality from the right endpoint. -/
theorem negLogSurv_G2 (hμ : Assumption23 μ) (hmhr : IsMHR μ) {b : ℝ} (hb : b ∈ μ.support)
    {u v : ℝ} (huv : u ≤ v) (hvb : v < b) :
    -Real.log (survival μ v) - -Real.log (survival μ u) ≤ hazardRate μ v * (v - u) := by
  have hSv := survival_pos_of_lt_top μ hb hvb
  have hhv := hazardRate_nonneg μ v
  -- the case where a support point lies below `u`
  have main : ∀ u', u' ≤ v → (∃ y1 ∈ μ.support, y1 ≤ u') →
      -Real.log (survival μ v) - -Real.log (survival μ u') ≤ hazardRate μ v * (v - u') := by
    intro u' huv' hx
    obtain ⟨y1, hy1, hy1u⟩ := hx
    have hvs : v ∈ μ.support := hμ.support_ordConnected.out hy1 hb ⟨hy1u.trans huv', hvb.le⟩
    have hint : ∀ t ∈ Ioo u' v, t ∈ interior μ.support := fun t ht =>
      mem_interior_support μ hμ hy1 hb (hy1u.trans_lt ht.1) (ht.2.trans hvb)
    have hcS := survival_continuousOn μ hμ hb ⟨y1, hy1, hy1u⟩ hvb.le
    have hpos : ∀ t ∈ Icc u' v, survival μ t ≠ 0 := fun t ht =>
      (lt_of_lt_of_le hSv (survival_antitone μ ht.2)).ne'
    have hcL : ContinuousOn (fun t => -Real.log (survival μ t) - hazardRate μ v * t) (Icc u' v) :=
      (hcS.log hpos).neg.sub (continuousOn_const.mul continuousOn_id)
    have hd : ∀ t ∈ Ioo u' v, HasDerivWithinAt
        (fun t => -Real.log (survival μ t) - hazardRate μ v * t)
        (hazardRate μ t - hazardRate μ v * 1) (Ici t) t := fun t ht =>
      (hasDerivWithinAt_negLogSurv μ hμ hb (hint t ht) (ht.2.trans hvb)).sub
        ((hasDerivWithinAt_id t _).const_mul _)
    have hbd : ∀ t ∈ Ioo u' v, hazardRate μ t - hazardRate μ v * 1 ≤ 0 := by
      intro t ht
      have hts : t ∈ μ.support := interior_subset (hint t ht)
      have := hmhr ⟨hts, cdf_lt_one_of_lt_top μ hb (ht.2.trans hvb)⟩
        ⟨hvs, cdf_lt_one_of_lt_top μ hb hvb⟩ ht.2.le
      linarith
    have := rd_le huv' hcL hd hbd
    simp only [zero_mul] at this
    linarith
  by_cases hx : ∃ y1 ∈ μ.support, y1 ≤ u
  · exact main u huv hx
  push Not at hx
  have hne : μ.support.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hbdd : BddBelow μ.support := ⟨u, fun y hy => (hx y hy).le⟩
  set a0 := sInf μ.support
  have ha0 : a0 ∈ μ.support := Measure.isClosed_support.csInf_mem hne hbdd
  have hua : u < a0 := hx a0 ha0
  have hSu : survival μ u = 1 := survival_eq_one_below μ fun y hy => (hx y hy).le
  have hSa : survival μ a0 = 1 := survival_eq_one_below μ fun y hy => csInf_le hbdd hy
  rcases lt_or_ge v a0 with hva | hva
  · have hSv1 : survival μ v = 1 := survival_eq_one_below μ fun y hy =>
      (hva.trans_le (csInf_le hbdd hy)).le
    rw [hSv1, hSu]; simp only [Real.log_one, neg_zero, sub_self]
    exact mul_nonneg hhv (by linarith)
  · have h := main a0 hva ⟨a0, ha0, le_rfl⟩
    rw [hSa] at h; rw [hSu]
    have : hazardRate μ v * (v - a0) ≤ hazardRate μ v * (v - u) :=
      mul_le_mul_of_nonneg_left (by linarith) hhv
    linarith

end CMDAux


open MeasureTheory Set Filter Topology

namespace CMDAux

theorem integral_exp_geom (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t)) ^ k * Real.exp (-t) = 1 / (k + 1) := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1))
      ((1 - Real.exp (-x)) ^ k * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have := ((hasDerivAt_neg x).exp).const_sub 1
      simpa using this
    have := (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-x)) ^ k * Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.out])
    exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  have ht : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1)) atTop
      (𝓝 ((1 - 0) ^ (k + 1) / (k + 1))) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero
    exact ((tendsto_const_nhds.sub this).pow (k + 1)).div_const _
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht]
  simp

theorem integrableOn_exp_geom (k : ℕ) :
    IntegrableOn (fun t => (1 - Real.exp (-t)) ^ k * Real.exp (-t)) (Ioi (0 : ℝ)) := by
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1))
      ((1 - Real.exp (-x)) ^ k * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have := ((hasDerivAt_neg x).exp).const_sub 1
      simpa using this
    have := (h1.pow (k + 1)).div_const ((k : ℝ) + 1)
    refine this.congr_deriv ?_
    push_cast
    field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (1 - Real.exp (-x)) ^ k * Real.exp (-x) := by
    intro x hx
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hx.out])
    exact mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le
  have ht : Tendsto (fun t : ℝ => (1 - Real.exp (-t)) ^ (k + 1) / (k + 1)) atTop
      (𝓝 ((1 - 0) ^ (k + 1) / (k + 1))) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero
    exact ((tendsto_const_nhds.sub this).pow (k + 1)).div_const _
  exact integrableOn_Ioi_deriv_of_nonneg' hd hpos ht

theorem one_sub_pow_eq_sum (n : ℕ) (t : ℝ) :
    1 - (1 - Real.exp (-t)) ^ n =
      ∑ k ∈ Finset.range n, (1 - Real.exp (-t)) ^ k * Real.exp (-t) := by
  have := geom_sum_mul (1 - Real.exp (-t)) n
  rw [← Finset.sum_mul]
  linarith

theorem integrableOn_one_sub_pow (n : ℕ) :
    IntegrableOn (fun t => 1 - (1 - Real.exp (-t)) ^ n) (Ioi (0 : ℝ)) := by
  simp_rw [one_sub_pow_eq_sum]
  exact integrable_finset_sum _ fun k _ => integrableOn_exp_geom k

theorem integral_one_sub_pow (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (1 - (1 - Real.exp (-t)) ^ n) = (harmonic n : ℝ) := by
  simp_rw [one_sub_pow_eq_sum]
  rw [integral_finset_sum _ fun k _ => integrableOn_exp_geom k]
  simp_rw [integral_exp_geom]
  simp [harmonic, one_div]

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- Probability integral transform for the (left-continuous) survival function. -/
theorem pit {u : ℝ} (hu : 0 ≤ u) : μ {y | survival μ y ≤ u} ≤ ENNReal.ofReal u := by
  set A := {y | survival μ y ≤ u} with hAdef
  have hup : ∀ y ∈ A, ∀ y', y ≤ y' → y' ∈ A := fun y hy y' h =>
    (survival_antitone μ h).trans hy
  have key : ∀ a : ℕ → ℝ, Antitone a → (∀ k, a k ∈ A) → A ⊆ ⋃ k, Ici (a k) →
      μ A ≤ ENNReal.ofReal u := by
    intro a ha hA hsub
    have hmono : Monotone fun k => Ici (a k) := fun i j hij => Ici_subset_Ici.2 (ha hij)
    have ht := tendsto_measure_iUnion_atTop (μ := μ) hmono
    calc μ A ≤ μ (⋃ k, Ici (a k)) := measure_mono hsub
      _ ≤ ENNReal.ofReal u := le_of_tendsto' ht fun k => by
          have := hA k
          simp only [hAdef, mem_setOf_eq, survival] at this
          exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hu).2 this
  by_cases hne : A.Nonempty
  · by_cases hbdd : BddBelow A
    · set y0 := sInf A
      by_cases hy0 : y0 ∈ A
      · apply key (fun _ => y0) antitone_const (fun _ => hy0)
        intro y hy; exact mem_iUnion.2 ⟨0, csInf_le hbdd hy⟩
      · apply key (fun k => y0 + 1 / ((k : ℝ) + 1))
        · intro i j hij
          simp only
          have : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
          linarith
        · intro k
          have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          obtain ⟨a, haA, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf A < y0 + 1 / ((k : ℝ) + 1) by
            linarith)
          exact hup a haA _ hlt.le
        · intro y hy
          have h1 : y0 ≤ y := csInf_le hbdd hy
          have h2 : y0 < y := lt_of_le_of_ne h1 (fun h => hy0 (h ▸ hy))
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h2)
          exact mem_iUnion.2 ⟨k, by simp only [mem_Ici]; linarith⟩
    · apply key (fun k => -(k : ℝ))
      · intro i j hij; simp only [neg_le_neg_iff]; exact_mod_cast hij
      · intro k
        rw [not_bddBelow_iff] at hbdd
        obtain ⟨a, haA, hlt⟩ := hbdd (-(k : ℝ))
        exact hup a haA _ hlt.le
      · intro y _
        obtain ⟨k, hk⟩ := exists_nat_ge (-y)
        exact mem_iUnion.2 ⟨k, by simp only [mem_Ici]; linarith⟩
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp

theorem measurable_survival : Measurable (survival μ) := (survival_antitone μ).measurable

theorem measurable_ell (q : ℝ) : Measurable fun y => Real.log (q / survival μ y) :=
  Real.measurable_log.comp ((measurable_survival μ).const_div q)

theorem tail_ell {q t : ℝ} (hq : 0 < q) :
    μ {y | t < Real.log (q / survival μ y)} ≤ ENNReal.ofReal (q * Real.exp (-t)) := by
  refine le_trans (measure_mono ?_) (pit μ (by positivity))
  intro y hy
  simp only [mem_setOf_eq] at hy ⊢
  have hS0 : 0 ≤ survival μ y := ENNReal.toReal_nonneg
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · have hqS : 0 < q / survival μ y := div_pos hq h
    rw [Real.lt_log_iff_exp_lt hqS, lt_div_iff₀ h] at hy
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos t)]
    linarith

theorem prob_exists_mem {n : ℕ} {A : Set ℝ} (hA : MeasurableSet A) :
    ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, w i ∈ A}).toReal = 1 - (1 - (μ A).toReal) ^ n := by
  have hmeas : MeasurableSet {w : Fin n → ℝ | ∃ i, w i ∈ A} := by
    have : {w : Fin n → ℝ | ∃ i, w i ∈ A} = ⋃ i, (fun w => w i) ⁻¹' A := by ext w; simp
    rw [this]; exact MeasurableSet.iUnion fun i => measurable_pi_apply i hA
  have hc : {w : Fin n → ℝ | ∃ i, w i ∈ A}ᶜ = Set.pi univ fun _ => Aᶜ := by
    ext w; simp
  have h3 : ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, w i ∈ A}) = 1 - ∏ _ : Fin n, μ Aᶜ := by
    have := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ) hmeas.compl
    rw [compl_compl, hc, Measure.pi_pi] at this
    exact this
  have h2 : (μ Aᶜ).toReal = 1 - (μ A).toReal := by
    rw [prob_compl_eq_one_sub hA, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  rw [h3, ENNReal.toReal_sub_of_le (by
      calc ∏ _ : Fin n, μ Aᶜ ≤ ∏ _ : Fin n, (1 : ENNReal) :=
            Finset.prod_le_prod' fun _ _ => prob_le_one
        _ = 1 := by simp) ENNReal.one_ne_top,
    ENNReal.toReal_prod]
  simp [h2]

/-- `Y = max(0, max_i ℓ(w_i))` is integrable with `E[Y] ≤ H_n`. -/
theorem expect_Y {n : ℕ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    Integrable (fun w : Fin n → ℝ => max 0 (⨆ i, Real.log (q / survival μ (w i))))
        (Measure.pi fun _ : Fin n => μ) ∧
      ∫ w, max 0 (⨆ i, Real.log (q / survival μ (w i))) ∂(Measure.pi fun _ : Fin n => μ) ≤
        (harmonic n : ℝ) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := Measure.pi fun _ : Fin n => μ
  set ℓ := fun y => Real.log (q / survival μ y) with hℓ
  set Y := fun w : Fin n → ℝ => max 0 (⨆ i, ℓ (w i)) with hY
  have hYm : Measurable Y :=
    measurable_const.max (Measurable.iSup fun i => (measurable_ell μ q).comp (measurable_pi_apply i))
  have hY0 : ∀ w, 0 ≤ Y w := fun w => le_max_left _ _
  have hlc := lintegral_eq_lintegral_meas_lt P (Eventually.of_forall hY0) hYm.aemeasurable
  -- tail bound
  have htail : ∀ t ∈ Ioi (0 : ℝ), P {w | t < Y w} ≤
      ENNReal.ofReal (1 - (1 - Real.exp (-t)) ^ n) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set B := {y | t < ℓ y}
    have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_ell μ q)
    have hset : {w | t < Y w} = {w | ∃ i, w i ∈ B} := by
      ext w
      simp only [mem_setOf_eq, hY, lt_max_iff, B]
      constructor
      · rintro (h | h)
        · exact absurd h (not_lt.2 ht0.le)
        · exact (lt_ciSup_iff (Finite.bddAbove_range _)).1 h
      · rintro ⟨i, hi⟩
        exact Or.inr (lt_of_lt_of_le hi (le_ciSup (f := fun i => ℓ (w i)) (Finite.bddAbove_range _) i))
    rw [hset]
    have hmB : (μ B).toReal ≤ Real.exp (-t) := by
      have h1 := tail_ell μ (t := t) hq
      have h2 : (μ B).toReal ≤ q * Real.exp (-t) :=
        (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1 h1
      have h3 : q * Real.exp (-t) ≤ Real.exp (-t) := by
        have := Real.exp_pos (-t); nlinarith
      linarith
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hep := Real.exp_pos (-t)
    have hmB0 : (μ B).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
      have : (1 - Real.exp (-t)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith), prob_exists_mem μ hB]
    have : (1 - Real.exp (-t)) ^ n ≤ (1 - (μ B).toReal) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith) n
    linarith
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ 1 - (1 - Real.exp (-t)) ^ n := by
    intro t ht
    have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.out])
    have hep := Real.exp_pos (-t)
    have : (1 - Real.exp (-t)) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  have hbound : ∫⁻ w, ENNReal.ofReal (Y w) ∂P ≤ ENNReal.ofReal (harmonic n : ℝ) := by
    rw [hlc, ← integral_one_sub_pow n,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_one_sub_pow n)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn))]
    exact setLIntegral_mono (by fun_prop) htail
  have hint : Integrable Y P := by
    refine ⟨hYm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hY0)]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hY0) hYm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by exact_mod_cast (harmonic_pos hn.ne').le) hbound

end CMDAux


open MeasureTheory ProbabilityTheory Set Filter Topology ContractMechDesigner

namespace CMDAux

/-- Conditional Barlow–Proschan bound: if `-log Pr[Y ≥ ·]` admits supporting lines on `[0, b)`,
then `E[Y⁺] ≤ e · m · Pr[Y ≥ m]` for `m = E[Y⁺]/Pr[Y ≥ 0] ∈ [0, b]`. -/
theorem bp_cond (ν : Measure ℝ) [IsProbabilityMeasure ν] {b : ℝ} (hνb : ν (Ioi b) = 0)
    (hpos : ∀ y < b, 0 < survival ν y)
    (hSL : ∀ M, 0 ≤ M → M < b → ∃ β, ∀ y, 0 ≤ y → y ≤ b → 0 < survival ν y →
      -Real.log (survival ν M) + β * (y - M) ≤ -Real.log (survival ν y)) :
    ∫ y, max y 0 ∂ν = 0 ∨
      ∃ m, 0 ≤ m ∧ m ≤ b ∧ ∫ y, max y 0 ∂ν ≤ Real.exp 1 * (m * survival ν m) := by
  set S := survival ν with hSdef
  set q := S 0 with hqdef
  set E := ∫ y, max y 0 ∂ν with hEdef
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hqreal : q = ν.real (Ici 0) := rfl
  have hEq : E = ∫ y in Ici 0, y ∂ν := by
    rw [hEdef, ← integral_indicator measurableSet_Ici]
    congr 1; funext y
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem (mem_Ici.2 hy), max_eq_left hy]
    · rw [indicator_of_notMem (fun h => hy (mem_Ici.1 h)), max_eq_right (not_le.1 hy).le]
  have hae_b : ∀ᵐ y ∂ν, y ≤ b := by
    rw [ae_iff]
    have e : {a : ℝ | ¬ a ≤ b} = Ioi b := by ext a; simp
    rw [e]; exact hνb
  have hae_S : ∀ᵐ y ∂ν, 0 < S y := by
    rw [ae_iff]
    have e : {a : ℝ | ¬ 0 < S a} = {a | S a ≤ 0} := by ext a; simp
    rw [e]
    exact le_antisymm (by simpa using pit ν (le_refl (0 : ℝ))) bot_le
  rcases hq0.eq_or_lt with hq | hq
  · left
    have h0 : ν (Ici 0) = 0 := by
      have : (ν (Ici 0)).toReal = 0 := hq.symm
      rcases (ENNReal.toReal_eq_zero_iff _).1 this with h | h
      · exact h
      · exact absurd h (measure_ne_top _ _)
    rw [hEq, Measure.restrict_eq_zero.2 h0, integral_zero_measure]
  right
  have hb0 : 0 ≤ b := by
    by_contra hb
    have : ν (Ici 0) = 0 := measure_mono_null (fun y hy => lt_of_lt_of_le (not_le.1 hb) hy) hνb
    have : q = 0 := by rw [hqreal, measureReal_def, this, ENNReal.toReal_zero]
    linarith
  -- integrability of `y` on `Ici 0`
  have hrb : ∀ᵐ y ∂(ν.restrict (Ici 0)), 0 ≤ y ∧ y ≤ b := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae hae_b] with y h1 h2
    exact ⟨h1, h2⟩
  have hint_id : IntegrableOn (fun y : ℝ => y) (Ici 0) ν := by
    refine Measure.integrableOn_of_bounded (M := b) (measure_ne_top _ _)
      measurable_id.aestronglyMeasurable ?_
    filter_upwards [hrb] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2
  have hE0 : 0 ≤ E := by rw [hEq]; exact setIntegral_nonneg measurableSet_Ici fun y hy => hy
  have hEb : E ≤ b * q := by
    rw [hEq]
    have := integral_mono_ae hint_id (integrable_const b) (by
      filter_upwards [hrb] with y hy using hy.2)
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at this
    rw [hqreal, measureReal_def]; linarith
  set m := E / q with hmdef
  have hm0 : 0 ≤ m := div_nonneg hE0 hq.le
  have hmb : m ≤ b := by rw [hmdef, div_le_iff₀ hq]; linarith
  have hEm : E = m * q := by rw [hmdef]; field_simp
  refine ⟨m, hm0, hmb, ?_⟩
  -- it suffices to show `q ≤ e · S m`
  suffices hkey : q ≤ Real.exp 1 * S m by
    rw [hEm]
    have := mul_le_mul_of_nonneg_left hkey hm0
    linarith
  rcases hmb.lt_or_eq with hmb' | hmb'
  · have hSm := hpos m hmb'
    obtain ⟨β, hβ⟩ := hSL m hm0 hmb'
    set ℓ := fun y => Real.log (q / S y) with hℓ
    set Z := (Ici (0:ℝ)).indicator ℓ with hZ
    have hZ0 : ∀ y, 0 ≤ Z y := by
      intro y
      by_cases hy : 0 ≤ y
      · rw [hZ, indicator_of_mem (mem_Ici.2 hy)]
        simp only [hℓ]
        have hSy : S y ≤ q := survival_antitone ν hy
        rcases (show 0 ≤ S y from ENNReal.toReal_nonneg).eq_or_lt with h | h
        · rw [← h, div_zero, Real.log_zero]
        · exact Real.log_nonneg ((le_div_iff₀ h).2 (by linarith))
      · rw [hZ, indicator_of_notMem (fun h => hy (mem_Ici.1 h))]
    have hZm : Measurable Z := (measurable_ell ν q).indicator measurableSet_Ici
    -- tail bound and layer cake
    have hlc := lintegral_eq_lintegral_meas_lt ν (Eventually.of_forall hZ0) hZm.aemeasurable
    have htail : ∀ t ∈ Ioi (0 : ℝ), ν {y | t < Z y} ≤ ENNReal.ofReal (q * Real.exp (-t)) := by
      intro t ht
      refine le_trans (measure_mono ?_) (tail_ell ν (t := t) hq)
      intro y hy
      simp only [mem_setOf_eq] at hy ⊢
      by_cases h0 : 0 ≤ y
      · rwa [hZ, indicator_of_mem (mem_Ici.2 h0)] at hy
      · rw [hZ, indicator_of_notMem (fun h => h0 (mem_Ici.1 h))] at hy
        exact absurd hy (not_lt.2 (le_of_lt ht))
    have hexpint : IntegrableOn (fun t => q * Real.exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul q
    have hbound : ∫⁻ y, ENNReal.ofReal (Z y) ∂ν ≤ ENNReal.ofReal q := by
      rw [hlc]
      calc ∫⁻ t in Ioi 0, ν {y | t < Z y} ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (q * Real.exp (-t)) :=
            setLIntegral_mono (by fun_prop) htail
        _ = ENNReal.ofReal (∫ t in Ioi 0, q * Real.exp (-t)) := by
            rw [ofReal_integral_eq_lintegral_ofReal hexpint
              ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ =>
                mul_nonneg hq.le (Real.exp_pos _).le))]
        _ = ENNReal.ofReal q := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
    have hZint : Integrable Z ν := by
      refine ⟨hZm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hZ0)]
      exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
    have hZle : ∫ y, Z y ∂ν ≤ q := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hZ0) hZm.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hq.le hbound
    -- Jensen via the supporting line
    set Lf := fun y : ℝ => ℓ m + β * (y - m) with hLf
    have hLint : IntegrableOn Lf (Ici 0) ν :=
      (integrable_const (ℓ m)).integrableOn.add ((hint_id.sub (integrable_const m).integrableOn).const_mul β)
    have hline : ∀ᵐ y ∂ν, (Ici (0:ℝ)).indicator Lf y ≤ Z y := by
      filter_upwards [hae_b, hae_S] with y hyb hyS
      by_cases h0 : 0 ≤ y
      · rw [indicator_of_mem (mem_Ici.2 h0), hZ, indicator_of_mem (mem_Ici.2 h0)]
        have := hβ y h0 hyb hyS
        simp only [hLf, hℓ]
        rw [Real.log_div hq.ne' hSm.ne', Real.log_div hq.ne' hyS.ne']
        linarith
      · rw [indicator_of_notMem (fun h => h0 (mem_Ici.1 h)), hZ,
          indicator_of_notMem (fun h => h0 (mem_Ici.1 h))]
    have hA : IntegrableOn (fun y : ℝ => β * (y - m)) (Ici 0) ν := by
      have := (hint_id.sub (integrable_const m).integrableOn).const_mul β
      exact this
    have hLval : ∫ y, (Ici (0:ℝ)).indicator Lf y ∂ν = ℓ m * q := by
      rw [integral_indicator measurableSet_Ici]
      simp only [hLf]
      rw [integral_add (integrable_const (ℓ m)).integrableOn hA, integral_const_mul,
        integral_sub hint_id (integrable_const m).integrableOn, ← hEq,
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, ← hqreal, hEm]
      ring
    have hJ := integral_mono_ae ((hLint.integrable_indicator measurableSet_Ici)) hZint hline
    rw [hLval] at hJ
    have hℓm : ℓ m ≤ 1 := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc hq
      linarith
    simp only [hℓ] at hℓm
    have h1 : q / S m ≤ Real.exp 1 := (Real.log_le_iff_le_exp (div_pos hq hSm)).1 hℓm
    rwa [div_le_iff₀ hSm] at h1
  · -- `m = b`: `Y = b` almost surely on `{Y ≥ 0}`
    have hint0 : ∫ y in Ici 0, (b - y) ∂ν = 0 := by
      rw [integral_sub (integrable_const b).integrableOn hint_id, ← hEq, setIntegral_const,
        smul_eq_mul, ← hqreal, hEm, hmb']
      ring
    have hae00 := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hrb] with y hy; show (0:ℝ) ≤ b - y; linarith [hy.2])
      ((integrable_const b).integrableOn.sub hint_id)).1 hint0
    have hae0 : ∀ᵐ y ∂(ν.restrict (Ici 0)), b - y = 0 := hae00
    have hnull : ν (Ici 0 ∩ Iio b) = 0 := by
      have h1 : ν.restrict (Ici 0) (Iio b) = 0 := by
        rw [ae_iff] at hae0
        refine measure_mono_null (fun y hy => ?_) hae0
        simp only [mem_setOf_eq]
        have : y < b := hy
        linarith
      rwa [Measure.restrict_apply measurableSet_Iio, inter_comm] at h1
    have hle : ν (Ici 0) ≤ ν (Ici b) := by
      calc ν (Ici 0) ≤ ν (Ici 0 ∩ Iio b ∪ Ici b) := measure_mono (fun y hy => by
            rcases lt_or_ge y b with h | h
            · exact Or.inl ⟨hy, h⟩
            · exact Or.inr h)
        _ ≤ ν (Ici 0 ∩ Iio b) + ν (Ici b) := measure_union_le _ _
        _ = ν (Ici b) := by rw [hnull, zero_add]
    have : q ≤ S m := by
      rw [hmb', hqdef, hSdef]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hle
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hSm0 : 0 ≤ S m := ENNReal.toReal_nonneg
    nlinarith

end CMDAux


open Real Set

namespace CMDAux

/-- Elasticity `a f'(a)/f(a)` of `f(a) = 1 - (1-a)^n`. -/
noncomputable def psiN (n : ℕ) (a : ℝ) : ℝ := n * a * (1 - a) ^ (n - 1) / (1 - (1 - a) ^ n)

theorem one_sub_pow_pos' {n : ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hn : 0 < n) :
    0 < 1 - (1 - a) ^ n := by
  have h0 : 0 ≤ 1 - a := by linarith
  have h1 : 1 - a < 1 := by linarith
  have := pow_lt_one₀ h0 h1 hn.ne'
  linarith

theorem geom_pos {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 ≤ v) : 0 < ∑ i ∈ Finset.range n, v ^ i := by
  apply Finset.sum_pos' (fun i _ => pow_nonneg hv i)
  exact ⟨0, Finset.mem_range.2 hn, by simp⟩

theorem psiN_eq {n : ℕ} {a : ℝ} (ha : 0 < a) (hn : 0 < n) :
    psiN n a = n * (1 - a) ^ (n - 1) / ∑ i ∈ Finset.range n, (1 - a) ^ i := by
  unfold psiN
  rw [← mul_neg_geom_sum (1 - a) n, sub_sub_cancel, mul_comm (n : ℝ) a, mul_assoc,
    mul_div_mul_left _ _ ha.ne']

theorem psiN_nonneg {n : ℕ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hn : 0 < n) : 0 ≤ psiN n a := by
  rw [psiN_eq ha hn]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) _))
    (geom_pos hn (by linarith)).le

theorem psiN_anti {n : ℕ} (hn : 0 < n) {a a' : ℝ} (ha : 0 < a) (haa : a ≤ a') (ha1 : a' ≤ 1) :
    psiN n a' ≤ psiN n a := by
  have ha' : 0 < a' := ha.trans_le haa
  rw [psiN_eq ha hn, psiN_eq ha' hn]
  set v := 1 - a
  set v' := 1 - a'
  have hv' : 0 ≤ v' := by simp only [v']; linarith
  have hvv : v' ≤ v := by simp only [v, v']; linarith
  rw [div_le_div_iff₀ (geom_pos hn hv') (geom_pos hn (hv'.trans hvv))]
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.1 hi
  have hk : n - 1 = i + (n - 1 - i) := by omega
  rw [hk, pow_add, pow_add]
  have h1 : v' ^ (n - 1 - i) ≤ v ^ (n - 1 - i) := pow_le_pow_left₀ hv' hvv _
  have h2 : 0 ≤ v' ^ i * v ^ i := mul_nonneg (pow_nonneg hv' _) (pow_nonneg (hv'.trans hvv) _)
  calc v' ^ i * v' ^ (n - 1 - i) * v ^ i = (v' ^ i * v ^ i) * v' ^ (n - 1 - i) := by ring
    _ ≤ (v' ^ i * v ^ i) * v ^ (n - 1 - i) := mul_le_mul_of_nonneg_left h1 h2
    _ = v ^ i * v ^ (n - 1 - i) * v' ^ i := by ring

theorem hasDerivAt_Phi {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ≤ 0) :
    HasDerivAt (fun t => Real.log (1 - (1 - exp t) ^ n)) (psiN n (exp s)) s := by
  have he : 0 < exp s := exp_pos s
  have he1 : exp s ≤ 1 := exp_le_one_iff.2 hs
  have hpos := one_sub_pow_pos' he he1 hn
  have h := (((hasDerivAt_exp s).const_sub 1).pow n).const_sub 1 |>.log hpos.ne'
  refine (show HasDerivAt (fun t => Real.log (1 - (1 - exp t) ^ n)) _ s from h).congr_deriv ?_
  unfold psiN
  simp only [Pi.pow_apply]
  ring

theorem tangent_logf {n : ℕ} (hn : 0 < n) {a a0 : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (ha0 : 0 < a0)
    (ha01 : a0 ≤ 1) :
    psiN n a0 * (Real.log a0 - Real.log a) ≤
      Real.log (1 - (1 - a0) ^ n) - Real.log (1 - (1 - a) ^ n) := by
  set Φ := fun t => Real.log (1 - (1 - exp t) ^ n) with hΦ
  have hΦa : ∀ x, 0 < x → Φ (Real.log x) = Real.log (1 - (1 - x) ^ n) := by
    intro x hx; simp only [hΦ, exp_log hx]
  have hd : ∀ s ≤ (0:ℝ), HasDerivAt Φ (psiN n (exp s)) s := fun s hs => hasDerivAt_Phi hn hs
  have hcont : ∀ x y : ℝ, y ≤ 0 → ContinuousOn Φ (Icc x y) := fun x y hy s hs =>
    (hd s (hs.2.trans hy)).continuousAt.continuousWithinAt
  set t := Real.log a
  set t0 := Real.log a0
  have ht : t ≤ 0 := Real.log_nonpos ha.le ha1
  have ht0 : t0 ≤ 0 := Real.log_nonpos ha0.le ha01
  rw [← hΦa a0 ha0, ← hΦa a ha]
  rcases le_total a0 a with h | h
  · have htt : t0 ≤ t := Real.log_le_log ha0 h
    have := rd_le (f := Φ) (f' := fun s => psiN n (exp s)) (C := psiN n a0) htt (hcont _ _ ht)
      (fun s hs => (hd s (hs.2.le.trans ht)).hasDerivWithinAt)
      (fun s hs => by
        have h1 : a0 ≤ exp s := by
          rw [← exp_log ha0]; exact exp_le_exp.2 hs.1.le
        exact psiN_anti hn ha0 h1 (exp_le_one_iff.2 (hs.2.le.trans ht)))
    linarith
  · have htt : t ≤ t0 := Real.log_le_log ha h
    have := rd_le (f := fun s => -Φ s) (f' := fun s => -psiN n (exp s)) (C := -psiN n a0) htt
      (fun s hs => (hcont _ _ ht0 s hs).neg)
      (fun s hs => (hd s (hs.2.le.trans ht0)).hasDerivWithinAt.neg)
      (fun s hs => by
        have h1 : exp s ≤ a0 := by
          rw [← exp_log ha0]; exact exp_le_exp.2 hs.2.le
        have := psiN_anti hn (exp_pos s) h1 ha01
        linarith)
    linarith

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


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

theorem anySet_anti (laws : Fin n → Measure ℝ) {x y : ℝ} (hxy : x ≤ y) :
    anySet laws y ⊆ anySet laws x := by
  rintro w ⟨i, h1, h2⟩; exact ⟨i, h1, le_trans hxy h2⟩

theorem iInter_anySet (laws : Fin n → Measure ℝ) (x : ℝ) :
    ⋂ u > -x, anySet laws (-u) = anySet laws x := by
  ext w
  simp only [mem_iInter, gt_iff_lt]
  constructor
  · intro h
    -- for each u > -x some agent has vv ≥ -u; pick the agent with the largest vv among vvDom
    by_contra hne
    simp only [anySet, mem_setOf_eq, not_exists, not_and, not_le] at hne
    -- all real virtual values are < x
    classical
    let S : Finset (Fin n) := Finset.univ.filter fun j => w j ∈ vvDomain (laws j)
    have h0 := h (-x + 1) (by linarith)
    obtain ⟨i0, hi0, _⟩ := h0
    have hS : S.Nonempty := ⟨i0, by simp [S, hi0]⟩
    let φ : Fin n → ℝ := fun j => virtualValue (laws j) (w j)
    let mx := S.sup' hS φ
    obtain ⟨j0, hj0S, hj0⟩ := Finset.exists_mem_eq_sup' hS φ
    have hmx : mx < x := by
      rw [show mx = φ j0 from hj0]
      exact hne j0 (Finset.mem_filter.1 hj0S).2
    obtain ⟨i, hi, hiv⟩ := h (-((mx + x) / 2)) (by linarith)
    have : φ i ≤ mx := Finset.le_sup' φ (by simp [S, hi])
    simp only [neg_neg] at hiv
    have : virtualValue (laws i) (w i) = φ i := rfl
    linarith
  · intro hw u hu
    exact anySet_anti laws (by linarith) hw

theorem tendsto_anySet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (x : ℝ) :
    Tendsto (fun y => (P (anySet laws y)).toReal) (𝓝[<] x) (𝓝 (P (anySet laws x)).toReal) := by
  have h1 := tendsto_measure_biInter_gt (μ := P) (s := fun u => anySet laws (-u)) (a := -x)
    (fun u _ => (measurableSet_anySet laws _).nullMeasurableSet)
    (fun i j _ hij => anySet_anti laws (by linarith))
    ⟨-x + 1, by linarith, measure_ne_top _ _⟩
  rw [iInter_anySet] at h1
  have h2 := h1.comp (tendsto_neg_nhdsLT (a := x))
  have h3 : Tendsto (fun y => P (anySet laws y)) (𝓝[<] x) (𝓝 (P (anySet laws x))) := by
    refine h2.congr fun y => ?_
    simp
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3

theorem usc_anySet (laws : Fin n → Measure ℝ) (P : Measure (Fin n → ℝ)) [IsFiniteMeasure P]
    (r : ℝ) :
    UpperSemicontinuousOn (fun x => x * (P (anySet laws x)).toReal) (Icc 0 r) := by
  intro x hx c hc
  set g := fun y => (P (anySet laws y)).toReal
  have hg0 : 0 ≤ g x := ENNReal.toReal_nonneg
  apply eventually_nhdsWithin_of_eventually_nhds
  rw [← nhdsLT_sup_nhdsGE x, eventually_sup]
  constructor
  · have ht : Tendsto (fun y => y * g y) (𝓝[<] x) (𝓝 (x * g x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul (tendsto_anySet laws P x)
    exact ht.eventually (gt_mem_nhds hc)
  · have ht : Tendsto (fun y => y * g x) (𝓝[≥] x) (𝓝 (x * g x)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul tendsto_const_nhds
    filter_upwards [ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with y hy hyx
    have hy0 : 0 ≤ y := le_trans hx.1 hyx
    have : g y ≤ g x := ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (anySet_anti laws hyx))
    calc y * g y ≤ y * g x := mul_le_mul_of_nonneg_left this hy0
      _ < c := hy

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

/-- `U(t) = h(r - ⟨t,γ⟩)` with `h x = x · P(some real vv ≥ x)`. -/
theorem utility_identical' {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ)
    (hγ : ∀ i, gamma I i = γ) (t : Fin m → ℝ) :
    principalUtility I t = (∑ j, γ j - ∑ j, t j * γ j) *
      ((Measure.pi fun j => contribLaw I j)
        (anySet (contribLaw I) (∑ j, γ j - ∑ j, t j * γ j))).toReal := by
  rw [utility_identical I γ hγ t, sum_winSet]

theorem linear_sum {m : ℕ} (γ : Fin m → ℝ) (α : ℝ) :
    ∑ j, γ j - ∑ j, linearContract m α j * γ j = (1 - α) * ∑ j, γ j := by
  simp only [linearContract, ← Finset.mul_sum]; ring

/-- Existence of an optimal linear contract for identical reward profiles. -/
theorem exists_optimal_linear {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ)
    (hγ : ∀ i, gamma I i = γ) :
    ∃ α ∈ Icc (0 : ℝ) 1,
      (∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
      optimalPayoff I = principalUtility I (linearContract m α) := by
  have hopt : ∀ α : ℝ, 0 ≤ α → (∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m α)) →
      optimalPayoff I = principalUtility I (linearContract m α) := by
    intro α hα h
    have hg : IsGreatest (principalUtility I '' {t | IsContract t})
        (principalUtility I (linearContract m α)) :=
      ⟨⟨linearContract m α, fun _ => hα, rfl⟩, by
        rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩
    exact hg.csSup_eq
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
    have h0 : ∀ t, principalUtility I t = 0 := fun t => by
      rw [utility_identical I γ hγ t]; simp
    have : ∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m 0) := fun t _ => by
      rw [h0, h0]
    exact ⟨this, hopt 0 le_rfl this⟩
  · set r := ∑ j, γ j with hr
    have hγnn : ∀ j, 0 ≤ γ j := fun j => by
      rw [← hγ ⟨0, hn⟩]; exact mul_nonneg (I.lam_nonneg j) (I.rho_nonneg _ j)
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun j _ => hγnn j
    set P := Measure.pi fun j => contribLaw I j
    set h := fun x => x * (P (anySet (contribLaw I) x)).toReal with hh
    obtain ⟨xs, hxs, hmax⟩ := (usc_anySet (contribLaw I) P r).exists_isMaxOn
      (⟨0, le_rfl, hr0⟩ : (Icc (0 : ℝ) r).Nonempty) isCompact_Icc
    have hU : ∀ t, principalUtility I t = h (r - ∑ j, t j * γ j) := fun t =>
      utility_identical' I γ hγ t
    set α : ℝ := if r = 0 then 0 else 1 - xs / r with hαdef
    have hαx : r - ∑ j, linearContract m α j * γ j = xs := by
      rw [linear_sum]
      by_cases h0 : r = 0
      · have : xs = 0 := le_antisymm (h0 ▸ hxs.2) hxs.1
        simp [hαdef, h0, this, ← hr]
      · simp only [hαdef, h0, if_false]
        field_simp
        ring
    have hαI : α ∈ Icc (0 : ℝ) 1 := by
      by_cases h0 : r = 0
      · simp [hαdef, h0]
      · simp only [hαdef, h0, if_false]
        have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm h0)
        constructor
        · rw [sub_nonneg, div_le_one hrpos]; exact hxs.2
        · have : 0 ≤ xs / r := div_nonneg hxs.1 hr0
          linarith
    have hbound : ∀ t : Fin m → ℝ, IsContract t →
        principalUtility I t ≤ principalUtility I (linearContract m α) := by
      intro t ht
      rw [hU, hU, hαx]
      have hs0 : 0 ≤ ∑ j, t j * γ j := Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (hγnn j)
      by_cases hsr : ∑ j, t j * γ j ≤ r
      · exact hmax ⟨by linarith, by linarith⟩
      · have h1 : h (r - ∑ j, t j * γ j) ≤ 0 := by
          simp only [hh]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg
        have h2 : h 0 ≤ h xs := hmax ⟨le_rfl, hr0⟩
        have h3 : h 0 = 0 := by simp [hh]
        linarith
    exact ⟨α, hαI, hbound, hopt α hαI.1 hbound⟩

end CMDAux

open CMDAux ContractMechDesigner in
theorem part_ii_solution :
    ∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ), Admissible I → (∀ i, gamma I i = γ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1,
        principalUtility I (linearContract m α) =
          ∑ i, (1 - α) * (∑ j, γ j) *
            ((Measure.pi fun j => contribLaw I j)
              {w | w i ∈ vvDomain (contribLaw I i) ∧
                (1 - α) * (∑ j, γ j) ≤ virtualValue (contribLaw I i) (w i) ∧
                (∀ j, w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) ≤ virtualValue (contribLaw I i) (w i)) ∧
                (∀ j, j < i → w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) < virtualValue (contribLaw I i) (w i))}).toReal := by
  intro n m I γ _ hγ
  refine ⟨exists_optimal_linear I γ hγ, fun α _ => ?_⟩
  rw [utility_identical I γ hγ, linear_sum, Finset.mul_sum]
  rfl


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n : ℕ}

theorem survival_maxLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (hn : 0 < n) (z : ℝ) :
    survival (maxLaw μ n) z =
      ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}).toReal := by
  unfold survival maxLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  congr 2
  ext w
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [mem_preimage, mem_Ici, mem_setOf_eq]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := w)
    exact ⟨i, hi ▸ h⟩
  · rintro ⟨i, hi⟩
    exact le_trans hi (le_ciSup (Finite.bddAbove_range w) i)

theorem measurableSet_exists_ge (z : ℝ) : MeasurableSet {w : Fin n → ℝ | ∃ i, z ≤ w i} := by
  have : {w : Fin n → ℝ | ∃ i, z ≤ w i} = ⋃ i, (fun w : Fin n → ℝ => w i) ⁻¹' Ici z := by
    ext w; simp
  rw [this]
  exact MeasurableSet.iUnion fun i => measurable_pi_apply i measurableSet_Ici

/-- The set where some coordinate is outside `vvDomain` is null. -/
theorem pi_null_notVV (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) :
    (Measure.pi fun _ : Fin n => μ) {w | ∃ i, w i ∉ vvDomain μ} = 0 := by
  have : {w : Fin n → ℝ | ∃ i, w i ∉ vvDomain μ} =
      ⋃ i, (Function.eval i) ⁻¹' (vvDomain μ)ᶜ := by
    ext w; simp
  rw [this, measure_iUnion_null_iff]
  intro i
  exact Measure.pi_eval_preimage_null _ (ae_vvDomain μ hμ hr)

/-- Claim A. -/
theorem claimA (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {r : ℝ}
    (hr : μ (Ioi r) = 0) {z : ℝ} (hz : z ∈ vvDomain μ) :
    ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}).toReal ≤
      ((Measure.pi fun _ : Fin n => μ) (anySet (fun _ => μ) (virtualValue μ z))).toReal := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  calc (Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}
      ≤ (Measure.pi fun _ : Fin n => μ) (anySet (fun _ => μ) (virtualValue μ z) ∪
          {w | ∃ i, w i ∉ vvDomain μ}) := by
        apply measure_mono
        rintro w ⟨i, hi⟩
        by_cases hw : w i ∈ vvDomain μ
        · left; exact ⟨i, hw, hμ.regular.1 hz hw hi⟩
        · right; exact ⟨i, hw⟩
    _ ≤ _ + _ := measure_union_le _ _
    _ = _ := by rw [pi_null_notVV μ hμ hr, add_zero]

/-- Claim B: the smallest point with virtual value `≥ x`. -/
theorem claimB (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : Assumption23 μ) {x : ℝ}
    (hx : 0 < x) (hT : ∃ y ∈ vvDomain μ, x ≤ virtualValue μ y) :
    ∃ zx ∈ vvDomain μ, x ≤ virtualValue μ zx ∧
      ∀ y ∈ vvDomain μ, x ≤ virtualValue μ y → zx ≤ y := by
  set T := {y | y ∈ vvDomain μ ∧ x ≤ virtualValue μ y} with hTdef
  have hTne : T.Nonempty := by obtain ⟨y, h1, h2⟩ := hT; exact ⟨y, h1, h2⟩
  have hTbdd : BddBelow T := ⟨x, fun y hy => le_trans hy.2 (virtualValue_le μ y)⟩
  set zx := sInf T
  have hlow : ∀ y ∈ T, zx ≤ y := fun y hy => csInf_le hTbdd hy
  have hzs : zx ∈ μ.support := by
    have h1 : zx ∈ closure T := csInf_mem_closure hTne hTbdd
    have h2 : closure T ⊆ μ.support :=
      closure_minimal (fun y hy => hy.1.1) Measure.isClosed_support
    exact h2 h1
  by_cases hzT : zx ∈ T
  · exact ⟨zx, hzT.1, hzT.2, fun y hy hxy => hlow y ⟨hy, hxy⟩⟩
  · -- points of T accumulate at zx from the right
    have hfreq : ∃ᶠ y in 𝓝[>] zx, y ∈ T := by
      rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
      intro U hzU hU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU zx hzU
      obtain ⟨y, hyT, hylt⟩ := exists_lt_of_csInf_lt hTne (show sInf T < zx + ε by linarith)
      have hzy : zx < y := lt_of_le_of_ne (hlow y hyT) (fun h => hzT (h ▸ hyT))
      refine ⟨y, hball ?_, hyT, hzy⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
    obtain ⟨y0, hy0T, hzy0⟩ := (hfreq.and_eventually self_mem_nhdsWithin).exists
    have hcdf : cdf μ zx < 1 := cdf_lt_one_of_lt_top μ hy0T.1.1 hzy0
    set G : ℝ → ℝ := fun y => (y - x) * density μ y - (1 - cdf μ y)
    have hGT : ∀ y ∈ T, 0 ≤ G y := by
      rintro y ⟨⟨_, hy1 | hyd⟩, hxy⟩
      · simp only [G, hy1, sub_self, sub_zero]
        have : virtualValue μ y = y := virtualValue_top μ hy1
        exact mul_nonneg (by linarith) (density_nonneg μ y)
      · simp only [virtualValue] at hxy
        simp only [G]
        have : (1 - cdf μ y) / density μ y ≤ y - x := by linarith
        rw [div_le_iff₀ hyd] at this
        linarith
    have hGc : ContinuousWithinAt G (Ioi zx) zx := by
      have h1 : ContinuousWithinAt (density μ) (Ioi zx) zx :=
        (hμ.density_rightContinuous zx).mono Ioi_subset_Ici_self
      have h2 : ContinuousWithinAt (cdf μ) (Ioi zx) zx :=
        ((cdf μ).right_continuous zx).mono Ioi_subset_Ici_self
      exact ((continuousWithinAt_id.sub continuousWithinAt_const).mul h1).sub
        (continuousWithinAt_const.sub h2)
    have hG0 : 0 ≤ G zx :=
      isClosed_Ici.mem_of_frequently_of_tendsto (hfreq.mono fun y hy => hGT y hy) hGc.tendsto
    have hd : 0 < density μ zx := by
      rcases (density_nonneg μ zx).lt_or_eq with h | h
      · exact h
      · simp only [G, ← h, mul_zero, zero_sub] at hG0; linarith
    refine ⟨zx, ⟨hzs, Or.inr hd⟩, ?_, fun y hy hxy => hlow y ⟨hy, hxy⟩⟩
    simp only [virtualValue]
    have : (1 - cdf μ zx) / density μ zx ≤ zx - x := by
      rw [div_le_iff₀ hd]; simp only [G] at hG0; linarith
    linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology

namespace CMDAux

variable {n m : ℕ}

/-- Principal's utility when all rewards equal `r` and all payments equal `s`. -/
theorem utility_uniform (I : Instance n m) (r s : ℝ) (t : Fin m → ℝ)
    (hrew : ∀ i, reward I i = r) (hpay : ∀ i, payment I t i = s) :
    principalUtility I t = (r - s) *
      ((Measure.pi fun j => contribLaw I j) (anySet (contribLaw I) (r - s))).toReal := by
  have hshare : ∀ i, principalShare I t i = r - s := fun i => by
    rw [principalShare_eq, hrew, hpay]
  rw [← sum_winSet]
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

theorem payment_linear (I : Instance n m) (α : ℝ) (i : Fin n) :
    payment I (linearContract m α) i = α * reward I i := by
  simp [payment, linearContract, reward, Finset.mul_sum]

/-- Utility of the linear contract `α` with identical rewards `r`. -/
theorem utility_linear (I : Instance n m) (r α : ℝ) (hrew : ∀ i, reward I i = r) :
    principalUtility I (linearContract m α) = r * (1 - α) *
      ((Measure.pi fun j => contribLaw I j) (anySet (contribLaw I) (r * (1 - α)))).toReal := by
  rw [utility_uniform I r (α * r) _ hrew (fun i => by rw [payment_linear, hrew])]
  ring_nf

/-- `Pr[∃ i, z ≤ w_i] = 1 − (1 − Pr[w ≥ z])^n`. -/
theorem prob_exists_ge (μ : Measure ℝ) [IsProbabilityMeasure μ] (z : ℝ) :
    ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}).toReal = 1 - (1 - survival μ z) ^ n := by
  have hc : {w : Fin n → ℝ | ∃ i, z ≤ w i}ᶜ = Set.pi univ fun _ => Iio z := by
    ext w; simp
  have h1 := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ)
    (measurableSet_exists_ge (n := n) z)
  rw [hc, Measure.pi_pi] at h1
  have h2 : (μ (Iio z)).toReal = 1 - survival μ z := by
    unfold survival
    rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp
  have h3 : ((Measure.pi fun _ : Fin n => μ) {w | ∃ i, z ≤ w i}) =
      1 - ∏ _ : Fin n, μ (Iio z) := by
    have := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ)
      (measurableSet_exists_ge (n := n) z).compl
    rw [compl_compl, hc, Measure.pi_pi] at this
    exact this
  rw [h3, ENNReal.toReal_sub_of_le (by
      calc ∏ _ : Fin n, μ (Iio z) ≤ ∏ _ : Fin n, (1 : ENNReal) :=
            Finset.prod_le_prod' fun _ _ => prob_le_one
        _ = 1 := by simp) ENNReal.one_ne_top,
    ENNReal.toReal_prod]
  simp [h2]

/-- Lemma C.12 with `k = 1` (survival form). -/
theorem lemma_C_12_one (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Assumption23 μ) (hmhr : IsMHR μ) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    r * (1 - α) * (1 - (1 - survival μ (r * (1 - α)) / Real.exp 1) ^ n) ≤
      principalUtility I (linearContract m α) := by
  rw [utility_linear I r α hr]
  have hlaws : contribLaw I = fun _ => μ := funext hF
  rw [hlaws]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [anySet]
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hr] at this
  have hr0 : 0 < r := by
    by_contra h; push Not at h
    have : cdf μ 0 = 1 := cdf_eq_one_of_upper μ fun y hy =>
      (support_subset_Iic μ hμr hy).trans h
    exact absurd this hμ.nondegenerate.ne
  set x := r * (1 - α) with hx
  have hx0 : 0 ≤ x := mul_nonneg hr0.le (by linarith [hα.2])
  set P := Measure.pi fun _ : Fin n => μ
  have hP0 : 0 ≤ (P (anySet (fun _ => μ) x)).toReal := ENNReal.toReal_nonneg
  rcases hx0.eq_or_lt with hx0' | hxpos
  · rw [← hx0']; simp
  obtain ⟨b, hb, hub, hb1, hb0⟩ := exists_top μ hμ hμr
  have hS0 : 0 ≤ survival μ x := ENNReal.toReal_nonneg
  have hS1 : survival μ x ≤ 1 := survival_le_one μ x
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have hq1 : 0 ≤ 1 - survival μ x / Real.exp 1 := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  rcases lt_or_ge b x with hbx | hxb
  · have hS : survival μ x = 0 := by
      unfold survival
      have : μ (Ici x) = 0 := measure_mono_null (fun y hy => lt_of_lt_of_le hbx hy)
        (measure_Ioi_eq_zero_of_upper μ hub)
      simp [this]
    rw [hS]; simp only [zero_div, sub_zero, one_pow, sub_self, mul_zero]
    exact mul_nonneg hx0 hP0
  have hT : ∃ y ∈ vvDomain μ, x ≤ virtualValue μ y :=
    ⟨b, top_mem_vvDomain μ hb hb1, by rw [virtualValue_top μ hb1]; exact hxb⟩
  obtain ⟨zx, hzx, hxz, hmin⟩ := claimB μ hμ hxpos hT
  have hzb : zx ≤ b := hmin b (top_mem_vvDomain μ hb hb1) (by rw [virtualValue_top μ hb1]; exact hxb)
  -- survival at `zx` is at least `S(x)/e`
  have hSz : survival μ x / Real.exp 1 ≤ survival μ zx := by
    rcases le_or_gt zx x with hzx' | hzx'
    · calc survival μ x / Real.exp 1 ≤ survival μ x :=
            div_le_self hS0 he.le
        _ ≤ survival μ zx := survival_antitone μ hzx'
    · have h := survival_ge_of_hazard μ hμ hb (x := x) (z := zx) (K := 1 / (zx - x))
        (by have : 0 < zx - x := by linarith
            positivity) hzx'.le hzb
        (fun y hy hys => hazard_le_of_min μ hμ hmhr hb hy.1 hy.2 hzb hys hmin)
      have : 1 / (zx - x) * (zx - x) = 1 := by field_simp
      rw [this, Real.exp_neg, ← div_eq_mul_inv] at h
      exact h
  have hA := claimA (n := n) μ hμ hμr hzx
  have hanti := anySet_anti (fun _ : Fin n => μ) hxz
  have hB : (P (anySet (fun _ => μ) (virtualValue μ zx))).toReal ≤
      (P (anySet (fun _ => μ) x)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hanti)
  rw [prob_exists_ge] at hA
  have hpow : (1 - survival μ zx) ^ n ≤ (1 - survival μ x / Real.exp 1) ^ n := by
    apply pow_le_pow_left₀ (by linarith [survival_le_one μ zx]) (by linarith)
  apply mul_le_mul_of_nonneg_left _ hx0
  linarith

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner Filter Topology Real

namespace CMDAux

theorem conc_pow (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - (1 - a) ^ n) / exp 1 ≤ 1 - (1 - a / exp 1) ^ n := by
  have he := exp_pos 1
  have he1 : 1 ≤ exp 1 := one_le_exp (by norm_num)
  set l := 1 / exp 1 with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 := by rw [hl, div_le_one he]; exact he1
  have hc := (convexOn_pow n).2 (show 1 - a ∈ Ici (0:ℝ) from mem_Ici.2 (by linarith))
    (show (1:ℝ) ∈ Ici (0:ℝ) from mem_Ici.2 zero_le_one) hl0 (by linarith : 0 ≤ 1 - l)
    (by ring : l + (1 - l) = 1)
  simp only [smul_eq_mul, one_pow, mul_one] at hc
  have e1 : l * (1 - a) + (1 - l) = 1 - a / exp 1 := by rw [hl]; field_simp; ring
  rw [e1] at hc
  have e2 : (1 - (1 - a) ^ n) / exp 1 = l * (1 - (1 - a) ^ n) := by rw [hl]; field_simp
  rw [e2]
  linarith

theorem poa {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hn : 0 < n) (hμ : Assumption23 μ) (hmhr : IsMHR μ) (hr : ∀ i, reward I i = r)
    (hF : ∀ i, contribLaw I i = μ) :
    firstBest μ n ≤ Real.exp 2 * optimalPayoff I := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hμr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩; rwa [hF, hr] at this
  obtain ⟨b, hb, hub, hb1, _⟩ := exists_top μ hμ hμr
  have hμb : μ (Ioi b) = 0 := measure_Ioi_eq_zero_of_upper μ hub
  have hbr : b ≤ r := support_subset_Iic μ hμr hb
  set S := survival μ with hSdef
  set P := Measure.pi fun _ : Fin n => μ
  have hsup : Measurable fun w : Fin n → ℝ => ⨆ i, w i :=
    Measurable.iSup fun i => measurable_pi_apply i
  set ν := maxLaw μ n with hνdef
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hsup.aemeasurable
  have hSν : ∀ y, survival ν y = 1 - (1 - S y) ^ n := fun y => by
    rw [hνdef, survival_maxLaw μ hn y, prob_exists_ge]
  have hS0 : ∀ y, b < y → S y = 0 := by
    intro y hy
    simp only [hSdef, survival]
    rw [measure_mono_null (fun z hz => lt_of_lt_of_le hy (mem_Ici.1 hz)) hμb, ENNReal.toReal_zero]
  have hνb : ν (Ioi b) = 0 := by
    have hset : Ioi b = ⋃ k : ℕ, Ici (b + 1 / ((k : ℝ) + 1)) := by
      ext y; simp only [mem_Ioi, mem_iUnion, mem_Ici]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨k, by linarith⟩
      · rintro ⟨k, hk⟩
        have : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [hset, measure_iUnion_null_iff]
    intro k
    have hy : b < b + 1 / ((k : ℝ) + 1) := by
      have : (0:ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have h := hSν (b + 1 / ((k : ℝ) + 1))
    rw [hS0 _ hy, sub_zero, one_pow, sub_self] at h
    have h2 : (ν (Ici (b + 1 / ((k : ℝ) + 1)))).toReal = 0 := h
    rcases (ENNReal.toReal_eq_zero_iff _).1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (measure_ne_top _ _)
  have hpos : ∀ y < b, 0 < survival ν y := by
    intro y hy
    rw [hSν]
    exact one_sub_pow_pos' (survival_pos_of_lt_top μ hb hy) (survival_le_one μ y) hn
  have hSL : ∀ M, 0 ≤ M → M < b → ∃ β, ∀ y, 0 ≤ y → y ≤ b → 0 < survival ν y →
      -Real.log (survival ν M) + β * (y - M) ≤ -Real.log (survival ν y) := by
    intro M _ hMb
    have hSM : 0 < S M := survival_pos_of_lt_top μ hb hMb
    refine ⟨psiN n (S M) * hazardRate μ M, fun y _ hyb hyν => ?_⟩
    have hSy : 0 < S y := by
      rcases (show 0 ≤ S y from ENNReal.toReal_nonneg).eq_or_lt with h | h
      · rw [hSν, ← h] at hyν; simp at hyν
      · exact h
    have htan := tangent_logf hn hSy (survival_le_one μ y) hSM (survival_le_one μ M)
    have hL : hazardRate μ M * (y - M) ≤ Real.log (S M) - Real.log (S y) := by
      rcases le_total M y with h | h
      · have := negLogSurv_G1 μ hμ hmhr hb h hMb hyb hSy
        linarith
      · have := negLogSurv_G2 μ hμ hmhr hb h hMb
        nlinarith
    have hψ := psiN_nonneg hSM (survival_le_one μ M) hn
    rw [hSν, hSν]
    have := mul_le_mul_of_nonneg_left hL hψ
    nlinarith
  -- first best as an integral against `ν`
  have hfb : firstBest μ n = ∫ y, max y 0 ∂ν := by
    rw [hνdef, maxLaw, integral_map hsup.aemeasurable (by fun_prop)]
    rfl
  -- `U* ≥ 0`
  have hlin : ∀ α : ℝ, α ∈ Icc (0:ℝ) 1 → principalUtility I (linearContract m α) ≤ optimalPayoff I :=
    fun α hα => utility_le_optimalPayoff I μ r hn hr hF _ (fun _ => hα.1)
  have hU0 : 0 ≤ optimalPayoff I := by
    have h := lemma_C_12_one I r μ hμ hmhr hr hF 1 ⟨zero_le_one, le_rfl⟩
    have h2 := hlin 1 ⟨zero_le_one, le_rfl⟩
    simp only [sub_self, mul_zero, zero_mul] at h
    linarith
  have he2 : 0 < exp 2 := exp_pos 2
  rw [hfb]
  rcases bp_cond ν hνb hpos hSL with h0 | ⟨x, hx0, hxb, hE⟩
  · rw [h0]; positivity
  rcases hx0.eq_or_lt with hx | hx
  · rw [← hx, zero_mul, mul_zero] at hE
    linarith [mul_nonneg he2.le hU0]
  have hr0 : 0 < r := hx.trans_le (hxb.trans hbr)
  set α := 1 - x / r with hα
  have hα01 : α ∈ Icc (0:ℝ) 1 := by
    constructor
    · rw [hα, sub_nonneg, div_le_one hr0]; exact hxb.trans hbr
    · rw [hα]; linarith [div_nonneg hx0 hr0.le]
  have hrα : r * (1 - α) = x := by rw [hα]; field_simp; ring
  have h1 := lemma_C_12_one I r μ hμ hmhr hr hF α hα01
  rw [hrα] at h1
  have h2 := h1.trans (hlin α hα01)
  have hc := conc_pow n (ENNReal.toReal_nonneg : 0 ≤ S x) (survival_le_one μ x)
  have hxS : x * survival ν x / exp 1 ≤ optimalPayoff I := by
    rw [hSν, mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hc hx0) h2
  have he1 : exp 1 * exp 1 = exp 2 := by rw [← exp_add]; norm_num
  have he := exp_pos 1
  calc ∫ y, max y 0 ∂ν ≤ exp 1 * (x * survival ν x) := hE
    _ = exp 1 * exp 1 * (x * survival ν x / exp 1) := by field_simp
    _ ≤ exp 1 * exp 1 * optimalPayoff I := mul_le_mul_of_nonneg_left hxS (by positivity)
    _ = exp 2 * optimalPayoff I := by rw [he1]

end CMDAux


open MeasureTheory ProbabilityTheory Set ContractMechDesigner

theorem solution :
    ∀ {n m : ℕ} (I : Instance n m) (r : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → IsMHR μ → (∀ i, reward I i = r) → (∀ i, contribLaw I i = μ) →
      firstBest μ n ≤ Real.exp 2 * optimalPayoff I := by
  intro n m I r μ _ hn hμ hmhr hr hF
  exact CMDAux.poa I r μ hn hμ hmhr hr hF
