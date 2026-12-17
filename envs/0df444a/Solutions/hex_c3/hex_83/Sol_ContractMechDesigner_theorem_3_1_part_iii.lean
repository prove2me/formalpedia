-- Prove2me | solution 1 for ContractMechDesigner.theorem_3_1_part_iii
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:35:17.37748+00:00
-- url     : https://prove2.me/submissions/9ecbc090-0257-4347-b951-7ca645d33e3e

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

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

theorem contribLaw_Ioi {n m : ℕ} (I : Instance n m) (i : Fin n) :
    contribLaw I i (Ioi (reward I i)) = 0 := by
  unfold contribLaw
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  apply measure_mono_null _ (I.G_nonneg i)
  intro c hc
  simp only [mem_preimage, mem_Ioi] at hc
  simp only [mem_Iio]; linarith

end CMDAux

open CMDAux ContractMechDesigner in
theorem solution :
    (∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < n → Assumption23 μ → (∀ i, gamma I i = γ) → (∀ i, contribLaw I i = μ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      IsGreatest ((fun z => virtualValue μ z * survival (maxLaw μ n) z) '' vvDomain μ)
        (optimalPayoff I) ∧
      ∀ zStar ∈ vvDomain μ,
        (∀ z ∈ vvDomain μ, virtualValue μ z * survival (maxLaw μ n) z ≤
          virtualValue μ zStar * survival (maxLaw μ n) zStar) →
        ∃ α ∈ Icc (0 : ℝ) 1,
          (∀ t : Fin m → ℝ, IsContract t →
            principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
          ∃ θ : ℝ, (∀ i, IsRevenueMaximizer (contractedLaw I (linearContract m α) i) θ) ∧
            zStar = (1 - α) * (∑ j, γ j) + θ) := by
  intro n m I γ μ _ hn hμ hγ hF
  set r := ∑ j, γ j with hrdef
  have hrew : ∀ i, reward I i = r := fun i => by simp [reward, hγ, r]
  have hr : μ (Ioi r) = 0 := by
    have := contribLaw_Ioi I ⟨0, hn⟩
    rwa [hF, hrew] at this
  obtain ⟨b, hb, hub, hb1, hb0⟩ := exists_top μ hμ hr
  have hbr : b ≤ r := support_subset_Iic μ hr hb
  have hr0 : 0 < r := lt_of_lt_of_le hb0 hbr
  have hlaws : contribLaw I = fun _ => μ := funext hF
  set P := Measure.pi fun _ : Fin n => μ with hP
  set g : ℝ → ℝ := fun x => (P (anySet (fun _ => μ) x)).toReal with hg
  set h : ℝ → ℝ := fun x => x * g x with hh
  set ψ : ℝ → ℝ := fun z => virtualValue μ z * survival (maxLaw μ n) z with hψ
  have hU : ∀ α : ℝ, principalUtility I (linearContract m α) = h ((1 - α) * r) := by
    intro α
    rw [utility_identical' I γ hγ, linear_sum, hlaws]
  obtain ⟨α0, hα0, hbound0, hopt0⟩ := exists_optimal_linear I γ hγ
  set Us := optimalPayoff I with hUs
  have hUt : ∀ t : Fin m → ℝ, IsContract t → principalUtility I t ≤ Us := fun t ht =>
    hopt0 ▸ hbound0 t ht
  have hhle : ∀ x ∈ Icc (0 : ℝ) r, h x ≤ Us := by
    intro x hx
    have : (1 - (1 - x / r)) * r = x := by field_simp; ring
    rw [← this, ← hU]
    exact hUt _ fun _ => by
      simp only [linearContract]
      rw [sub_nonneg, div_le_one hr0]; exact hx.2
  have hUs0 : 0 ≤ Us := by
    have := hhle 0 ⟨le_rfl, hr0.le⟩
    simpa [hh] using this
  have hsurv : ∀ z, survival (maxLaw μ n) z = (P {w | ∃ i, z ≤ w i}).toReal :=
    fun z => survival_maxLaw μ hn z
  have hgnn : ∀ x, 0 ≤ g x := fun x => ENNReal.toReal_nonneg
  have hSnn : ∀ z, 0 ≤ survival (maxLaw μ n) z := fun z => ENNReal.toReal_nonneg
  -- upper bound
  have hupper : ∀ z ∈ vvDomain μ, ψ z ≤ Us := by
    intro z hz
    by_cases hneg : virtualValue μ z < 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg.le (hSnn z)) hUs0
    · push Not at hneg
      have hle : virtualValue μ z ≤ r :=
        le_trans (virtualValue_le μ z) (support_subset_Iic μ hr hz.1)
      calc ψ z ≤ h (virtualValue μ z) := by
            simp only [hψ, hh, hg]
            rw [hsurv]
            exact mul_le_mul_of_nonneg_left (claimA μ hμ hr hz) hneg
        _ ≤ Us := hhle _ ⟨hneg, hle⟩
  -- Claim B bound
  have hB : ∀ x, 0 < x → (∃ y ∈ vvDomain μ, x ≤ virtualValue μ y) →
      ∃ zx ∈ vvDomain μ, h x ≤ ψ zx := by
    intro x hx hT
    obtain ⟨zx, hzx, hxz, hmin⟩ := claimB μ hμ hx hT
    refine ⟨zx, hzx, ?_⟩
    simp only [hh, hψ, hg]
    rw [hsurv]
    have h1 : (P (anySet (fun _ => μ) x)).toReal ≤ (P {w | ∃ i, zx ≤ w i}).toReal := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono
      rintro w ⟨i, hi, hxi⟩
      exact ⟨i, hmin _ hi hxi⟩
    calc x * (P (anySet (fun _ => μ) x)).toReal ≤ x * (P {w | ∃ i, zx ≤ w i}).toReal :=
          mul_le_mul_of_nonneg_left h1 hx.le
      _ ≤ virtualValue μ zx * (P {w | ∃ i, zx ≤ w i}).toReal :=
          mul_le_mul_of_nonneg_right hxz ENNReal.toReal_nonneg
  -- the maximum is attained
  have hgreat : IsGreatest (ψ '' vvDomain μ) Us := by
    refine ⟨?_, by rintro _ ⟨z, hz, rfl⟩; exact hupper z hz⟩
    set x0 := (1 - α0) * r
    have hUx0 : Us = h x0 := by rw [hopt0, hU]
    by_cases hcase : 0 < x0 ∧ ∃ y ∈ vvDomain μ, x0 ≤ virtualValue μ y
    · obtain ⟨zx, hzx, hle⟩ := hB x0 hcase.1 hcase.2
      exact ⟨zx, hzx, le_antisymm (hupper zx hzx) (hUx0 ▸ hle)⟩
    · have hh0 : h x0 = 0 := by
        simp only [hh]
        by_cases hx0 : x0 = 0
        · rw [hx0, zero_mul]
        · have hx0pos : 0 < x0 := lt_of_le_of_ne
            (mul_nonneg (by linarith [hα0.2]) hr0.le) (Ne.symm hx0)
          have hT : ¬ ∃ y ∈ vvDomain μ, x0 ≤ virtualValue μ y := fun h => hcase ⟨hx0pos, h⟩
          have : anySet (fun _ : Fin n => μ) x0 = ∅ := by
            ext w; simp only [anySet, mem_setOf_eq, mem_empty_iff_false, iff_false]
            rintro ⟨i, hi, hxi⟩; exact hT ⟨w i, hi, hxi⟩
          simp [hg, this]
      have hbv := top_mem_vvDomain μ hb hb1
      refine ⟨b, hbv, le_antisymm (hupper b hbv) ?_⟩
      rw [hUx0, hh0]
      simp only [hψ, virtualValue_top μ hb1]
      exact mul_nonneg hb0.le (hSnn b)
  refine ⟨⟨α0, hα0, hbound0, hopt0⟩, hgreat, ?_⟩
  intro zs hzs hmax
  obtain ⟨zo, hzo, hzoeq⟩ := hgreat.1
  have hψzs : ψ zs = Us := le_antisymm (hupper zs hzs) (hzoeq ▸ hmax zo hzo)
  set x := virtualValue μ zs with hxdef
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have hzsb : zs < b := by
      rcases (hub zs hzs.1).lt_or_eq with h1 | h1
      · exact h1
      · exfalso; rw [hxdef, h1, virtualValue_top μ hb1] at hneg; linarith
    have hpos : 0 < survival (maxLaw μ n) zs := by
      rw [hsurv]
      apply ENNReal.toReal_pos _ (measure_ne_top _ _)
      have hsub : (Function.eval (⟨0, hn⟩ : Fin n)) ⁻¹' Ioi zs ⊆ {w | ∃ i, zs ≤ w i} :=
        fun w hw => ⟨⟨0, hn⟩, le_of_lt hw⟩
      refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
      rw [hP, (measurePreserving_eval (fun _ : Fin n => μ) (⟨0, hn⟩ : Fin n)).measure_preimage
        measurableSet_Ioi.nullMeasurableSet]
      exact (Measure.mem_support_iff_forall b).1 hb _ (Ioi_mem_nhds hzsb)
    have : ψ zs < 0 := mul_neg_of_neg_of_pos hneg hpos
    linarith
  have hxr : x ≤ r := le_trans (virtualValue_le μ zs) (support_subset_Iic μ hr hzs.1)
  set α := 1 - x / r with hαdef
  have hαI : α ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [hαdef, sub_nonneg, div_le_one hr0]; exact hxr
    · have := div_nonneg hx0 hr0.le; linarith
  have hαx : (1 - α) * r = x := by rw [hαdef]; field_simp; ring
  refine ⟨α, hαI, ?_, zs - x, ?_, by rw [hαx]; ring⟩
  · intro t ht
    have h1 : Us ≤ principalUtility I (linearContract m α) := by
      rw [hU, hαx, ← hψzs]
      simp only [hψ, hh, hg]
      rw [hsurv]
      exact mul_le_mul_of_nonneg_left (claimA μ hμ hr hzs) hx0
    exact le_trans (hUt t ht) h1
  · intro i
    have hcl : contractedLaw I (linearContract m α) i = μ.map fun w => w + -x := by
      rw [contractedLaw_eq_map, hF, hrew]
      congr 2
      funext w
      simp only [payment, linearContract, hγ, ← Finset.mul_sum, ← hrdef]
      have : α * r - r = -((1 - α) * r) := by ring
      rw [this, hαx]
    rw [hcl]
    refine ⟨?_, ?_⟩
    · rw [mem_support_map_add]; simpa using hzs.1
    · intro p hp
      rw [mem_support_map_add, sub_neg_eq_add] at hp
      simp only [postedRevenue, survival_map_add, sub_neg_eq_add]
      have := revenue_shift_max μ hμ hr hzs hp
      rw [← hxdef] at this
      simpa [add_sub_cancel_right, sub_add_cancel] using this
