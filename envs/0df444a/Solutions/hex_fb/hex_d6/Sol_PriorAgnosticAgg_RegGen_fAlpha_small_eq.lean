-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_fAlpha_small_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:39:43.884481+00:00
-- url     : https://prove2.me/submissions/a2afdeea-a3c1-4460-b63a-1f78c6bfe8f9

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Theorems.hex_cb.hex_c1.Thm_PriorAgnosticAgg_lemma_2_1
import Theorems.hex_0b.hex_e3.Thm_PriorAgnosticAgg_corollary_4_2
import Theorems.hex_96.hex_61.Thm_PriorAgnosticAgg_fAlpha_admissible

universe u
namespace PriorAgnosticAgg
open MeasureTheory Set

namespace Instance
variable (I : Instance.{u})

lemma theta_mem (p : Bool × I.S₁ × I.S₂) : I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨h0, h12, h1⟩ := I.hθ
  unfold theta stateVal; split_ifs <;> constructor <;> linarith

lemma measurable_theta : Measurable I.theta := by
  unfold theta stateVal
  exact (Measurable.of_discrete (f := fun b : Bool => if b then I.θ₂ else I.θ₁)).comp measurable_fst

lemma integrable_theta : Integrable I.theta I.law :=
  Integrable.of_bound I.measurable_theta.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      have := I.theta_mem p; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])

lemma sigma₁_le : I.sigma₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_fst.comp measurable_snd).comap_le
lemma sigma₂_le : I.sigma₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  (measurable_snd.comp measurable_snd).comap_le
lemma sigma₁₂_le : I.sigma₁₂ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
  measurable_snd.comap_le
lemma sigma₁_le_sigma₁₂ : I.sigma₁ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.1) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_fst.comap_le
lemma sigma₂_le_sigma₁₂ : I.sigma₂ ≤ I.sigma₁₂ := by
  show MeasurableSpace.comap ((fun q : I.S₁ × I.S₂ => q.2) ∘ (fun p : Bool × I.S₁ × I.S₂ => p.2)) _ ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono measurable_snd.comap_le

/-- conditional expectations of `θ` lie in `[0,1]` a.e. -/
lemma condExp_theta_mem (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    ∀ᵐ p ∂I.law, condExp m I.law I.theta p ∈ Set.Icc (0:ℝ) 1 := by
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law I.theta :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (I.theta_mem p).1)
  have h1 : condExp m I.law I.theta ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono I.integrable_theta (integrable_const _)
      (Filter.Eventually.of_forall fun p => (I.theta_mem p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩


/-- conditional expectations of `[0,1]`-valued measurable functions lie in `[0,1]` a.e. -/
lemma condExp_mem_Icc (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (g : Bool × I.S₁ × I.S₂ → ℝ)
    (hgm : @Measurable _ _ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) _ g) (hg : ∀ p, g p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, condExp m I.law g p ∈ Icc (0:ℝ) 1 := by
  have hgi : Integrable g I.law := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hg p).1, (hg p).2])
  have h0 : 0 ≤ᵐ[I.law] condExp m I.law g :=
    condExp_nonneg (Filter.Eventually.of_forall fun p => (hg p).1)
  have h1 : condExp m I.law g ≤ᵐ[I.law] condExp m I.law (fun _ => (1:ℝ)) :=
    condExp_mono hgi (integrable_const _) (Filter.Eventually.of_forall fun p => (hg p).2)
  rw [condExp_const (μ := I.law) hm] at h1
  filter_upwards [h0, h1] with p hp0 hp1 using ⟨hp0, hp1⟩

/-- the event `θ = θ₂` -/
def highSet : Set (Bool × I.S₁ × I.S₂) := {p | p.1 = true}

lemma measurableSet_highSet : MeasurableSet I.highSet :=
  measurable_fst (measurableSet_singleton true)

lemma highInd_eq : I.highInd = I.highSet.indicator 1 := by
  funext p; unfold highInd highSet; by_cases h : p.1 = true <;> simp [h]

lemma measurable_highInd : Measurable I.highInd := by
  rw [highInd_eq]; exact measurable_one.indicator I.measurableSet_highSet

lemma highInd_mem (p : Bool × I.S₁ × I.S₂) : I.highInd p ∈ Icc (0:ℝ) 1 := by
  unfold highInd; split_ifs <;> norm_num

lemma integrable_highInd : Integrable I.highInd I.law :=
  Integrable.of_bound I.measurable_highInd.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(I.highInd_mem p).1, (I.highInd_mem p).2])


lemma theta_eq : I.theta = fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p := by
  funext p; unfold theta stateVal highInd; split_ifs <;> ring

lemma condExp_theta (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂))) :
    condExp m I.law I.theta =ᵐ[I.law]
      fun p => I.θ₁ + (I.θ₂ - I.θ₁) * condExp m I.law I.highInd p := by
  rw [theta_eq]
  have e1 := condExp_add (m := m) (μ := I.law) (integrable_const I.θ₁)
    (I.integrable_highInd.const_mul (I.θ₂ - I.θ₁))
  have e2 := condExp_smul (m := m) (μ := I.law) (I.θ₂ - I.θ₁) I.highInd
  rw [condExp_const hm] at e1
  filter_upwards [e1, e2] with p hp1 hp2
  have : (fun p => I.θ₁ + (I.θ₂ - I.θ₁) * I.highInd p)
      = (fun _ => I.θ₁) + (fun p => (I.θ₂ - I.θ₁) * I.highInd p) := rfl
  rw [this, hp1]
  have : (fun p => (I.θ₂ - I.θ₁) * I.highInd p) = (I.θ₂ - I.θ₁) • I.highInd := rfl
  simp only [Pi.add_apply, this, hp2, Pi.smul_apply, smul_eq_mul]


lemma bdd_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) :
    ∀ᵐ p ∂I.law, ‖f p‖ ≤ 1 := by
  filter_upwards [h] with p hp
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1, hp.2]

lemma int_of_mem {f : Bool × I.S₁ × I.S₂ → ℝ} (hf : AEStronglyMeasurable f I.law)
    (h : ∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) : Integrable f I.law :=
  Integrable.of_bound hf 1 (I.bdd_of_mem h)

/-- pulling a bounded `m`-measurable factor out of `E[θ | m]` under the integral -/
lemma int_mul_condExp (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : Bool × I.S₁ × I.S₂ → ℝ) (hh : StronglyMeasurable[m] h)
    (hb : ∀ᵐ p ∂I.law, h p ∈ Icc (0:ℝ) 1) :
    ∫ p, h p * condExp m I.law I.theta p ∂I.law = ∫ p, h p * I.theta p ∂I.law := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh I.integrable_theta 1 (I.bdd_of_mem hb)
  calc ∫ p, h p * condExp m I.law I.theta p ∂I.law
      = ∫ p, condExp m I.law (h * I.theta) p ∂I.law := integral_congr_ae e.symm
    _ = ∫ p, (h * I.theta) p ∂I.law := integral_condExp hm
    _ = ∫ p, h p * I.theta p ∂I.law := rfl

lemma condExp_sm (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    StronglyMeasurable[I.sigma₁₂] (condExp m I.law I.theta) :=
  stronglyMeasurable_condExp.mono hm

/-- `E[(E[θ|m] − E[θ|s])²] = E[E[θ|s]²] − E[E[θ|m]²]` for `m ⊆ σ(s₁,s₂)`. -/
lemma int_sq_diff (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    ∫ p, (condExp m I.law I.theta p - I.bayes p) ^ 2 ∂I.law =
      ∫ p, I.bayes p ^ 2 ∂I.law - ∫ p, condExp m I.law I.theta p ^ 2 ∂I.law := by
  have hm0 := hm.trans I.sigma₁₂_le
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  set r := condExp m I.law I.theta with hr
  set b := I.bayes with hbdef
  have hrm : ∀ᵐ p ∂I.law, r p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem m hm0
  have hbm : ∀ᵐ p ∂I.law, b p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have rsm : StronglyMeasurable[I.sigma₁₂] r := I.condExp_sm m hm
  have rsm' : StronglyMeasurable[m] r := stronglyMeasurable_condExp
  have bsm : StronglyMeasurable[I.sigma₁₂] b := stronglyMeasurable_condExp
  have rae : AEStronglyMeasurable r I.law := (rsm.mono I.sigma₁₂_le).aestronglyMeasurable
  have bae : AEStronglyMeasurable b I.law := (bsm.mono I.sigma₁₂_le).aestronglyMeasurable
  have prod_mem : ∀ {f g : Bool × I.S₁ × I.S₂ → ℝ}, (∀ᵐ p ∂I.law, f p ∈ Icc (0:ℝ) 1) →
      (∀ᵐ p ∂I.law, g p ∈ Icc (0:ℝ) 1) → ∀ᵐ p ∂I.law, f p * g p ∈ Icc (0:ℝ) 1 := by
    intro f g hf hg
    filter_upwards [hf, hg] with p h1 h2
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith [h1.1, h1.2, h2.1, h2.2]⟩
  have irr : Integrable (fun p => r p * r p) I.law := I.int_of_mem (rae.mul rae) (prod_mem hrm hrm)
  have irb : Integrable (fun p => r p * b p) I.law := I.int_of_mem (rae.mul bae) (prod_mem hrm hbm)
  have ibb : Integrable (fun p => b p * b p) I.law := I.int_of_mem (bae.mul bae) (prod_mem hbm hbm)
  -- ∫ r b = ∫ r θ = ∫ r r
  have e1 : ∫ p, r p * b p ∂I.law = ∫ p, r p * I.theta p ∂I.law :=
    I.int_mul_condExp _ I.sigma₁₂_le r rsm hrm
  have e2 : ∫ p, r p * r p ∂I.law = ∫ p, r p * I.theta p ∂I.law :=
    I.int_mul_condExp m hm0 r rsm' hrm
  have hsq : ∀ p, (r p - b p) ^ 2 = (b p * b p - r p * r p) + 2 * (r p * r p - r p * b p) := by
    intro p; ring
  simp_rw [hsq]
  have i0 : ∫ p, (b p * b p - r p * r p + 2 * (r p * r p - r p * b p)) ∂I.law
      = ∫ p, (b p * b p - r p * r p) ∂I.law + ∫ p, 2 * (r p * r p - r p * b p) ∂I.law :=
    integral_add (ibb.sub irr) ((irr.sub irb).const_mul 2)
  have i1 : ∫ p, (b p * b p - r p * r p) ∂I.law = ∫ p, b p * b p ∂I.law - ∫ p, r p * r p ∂I.law :=
    integral_sub ibb irr
  have i2 : ∫ p, 2 * (r p * r p - r p * b p) ∂I.law
      = 2 * (∫ p, r p * r p ∂I.law - ∫ p, r p * b p ∂I.law) := by
    rw [integral_const_mul]; congr 1; exact integral_sub irr irb
  rw [i0, i1, i2, e1, ← e2]
  simp only [sq]; ring

lemma bayes_eq_of_hi (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : condExp I.sigma₁₂ I.law I.highInd =ᵐ[I.law] condExp m I.law I.highInd) :
    I.bayes =ᵐ[I.law] condExp m I.law I.theta := by
  filter_upwards [I.condExp_theta _ I.sigma₁₂_le, I.condExp_theta m hm, h] with p h1 h2 h3
  unfold bayes; rw [h1, h2, h3]

lemma measurable_report₁ : Measurable I.report₁ :=
  (stronglyMeasurable_condExp.mono I.sigma₁_le).measurable
lemma measurable_report₂ : Measurable I.report₂ :=
  (stronglyMeasurable_condExp.mono I.sigma₂_le).measurable



/-- pulling a bounded `m`-measurable factor out of `E[θ | m]` under the integral -/
lemma int_mul_condExp' (m : MeasurableSpace (Bool × I.S₁ × I.S₂))
    (hm : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)))
    (h : Bool × I.S₁ × I.S₂ → ℝ) (hh : StronglyMeasurable[m] h)
    (hb : ∀ᵐ p ∂I.law, ‖h p‖ ≤ 1) :
    ∫ p, h p * condExp m I.law I.theta p ∂I.law = ∫ p, h p * I.theta p ∂I.law := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh I.integrable_theta 1 hb
  calc ∫ p, h p * condExp m I.law I.theta p ∂I.law
      = ∫ p, condExp m I.law (h * I.theta) p ∂I.law := integral_congr_ae e.symm
    _ = ∫ p, (h * I.theta) p ∂I.law := integral_condExp hm
    _ = ∫ p, h p * I.theta p ∂I.law := rfl

end Instance


namespace LowAlpha
open Set

/-- the nonnegative multiplier part `q/x + (1-q)/(1-x)` -/
noncomputable def B (x q : ℝ) : ℝ := q / x + (1 - q) / (1 - x)

lemma core {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u ^ α * v ^ α / (1 + u ^ α * v ^ α)) ^ 2 ≤ 1 / 4 + α / 4 * (u + v - 2) := by
  set z := Real.sqrt (u * v) with hz
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have huv : 2 * z ≤ u + v := by
    have e : z = Real.sqrt u * Real.sqrt v := by rw [hz, Real.sqrt_mul hu.le]
    rw [e]
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  have hy : u ^ α * v ^ α = z ^ (2 * α) := by
    rw [← Real.mul_rpow hu.le hv.le, hz, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hb : u ^ α * v ^ α ≤ 1 + 2 * α * (z - 1) := by
    rw [hy]
    have := rpow_one_add_le_one_add_mul_self (s := z - 1) (by linarith) (p := 2 * α)
      (by linarith) (by linarith)
    simpa using this
  have hy0 : 0 ≤ u ^ α * v ^ α := by positivity
  set y := u ^ α * v ^ α
  have key : (y / (1 + y)) ^ 2 ≤ y / 4 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hy0 (sq_nonneg (1 - y))]
  have := mul_le_mul_of_nonneg_left huv h0
  nlinarith

lemma core' {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (1 / (1 + u ^ α * v ^ α)) ^ 2 ≤ 1 / 4 + α / 4 * (1 / u + 1 / v - 2) := by
  have h := core h0 h1 (one_div_pos.2 hu) (one_div_pos.2 hv)
  have hua : 0 < u ^ α := Real.rpow_pos_of_pos hu _
  have hva : 0 < v ^ α := Real.rpow_pos_of_pos hv _
  rw [one_div, one_div, Real.inv_rpow hu.le, Real.inv_rpow hv.le] at h
  have e : (u ^ α)⁻¹ * (v ^ α)⁻¹ / (1 + (u ^ α)⁻¹ * (v ^ α)⁻¹) = 1 / (1 + u ^ α * v ^ α) := by
    field_simp; ring
  rw [e] at h
  simpa [one_div] using h

/-- the pointwise certificate, on the almost-sure set where boundary reports are correct. -/
lemma pt {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) {x₁ x₂ q : ℝ} (hx₁ : x₁ ∈ Icc (0:ℝ) 1)
    (hx₂ : x₂ ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (a₁ : x₁ = 0 → q = 0) (b₁ : x₁ = 1 → q = 1) (a₂ : x₂ = 0 → q = 0) (b₂ : x₂ = 1 → q = 1) :
    (fAlpha α x₁ x₂ - q) ^ 2 + α ≤ 1 / 4 + α / 4 * (B x₁ q + B x₂ q) := by
  obtain ⟨l1, u1⟩ := hx₁; obtain ⟨l2, u2⟩ := hx₂; obtain ⟨lq, uq⟩ := hq
  unfold fAlpha
  split_ifs with hc hz ho
  · exfalso
    rcases hc with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have := a₁ (le_antisymm h1' l1); have := b₂ (le_antisymm u2 h2'); linarith
    · have := b₁ (le_antisymm u1 h1'); have := a₂ (le_antisymm h2' l2); linarith
  · push Not at hc
    rcases hz with h' | h'
    · have e1 : x₁ = 0 := le_antisymm h' l1
      have hq0 := a₁ e1
      have hx2 : x₂ < 1 := lt_of_le_of_ne u2 (fun h => by have := b₂ h; linarith)
      subst e1 hq0
      have : 1 ≤ 1 / (1 - x₂) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
    · have e2 : x₂ = 0 := le_antisymm h' l2
      have hq0 := a₂ e2
      have hx1 : x₁ < 1 := lt_of_le_of_ne u1 (fun h => by have := b₁ h; linarith)
      subst e2 hq0
      have : 1 ≤ 1 / (1 - x₁) := by rw [le_div_iff₀ (by linarith)]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
  · push Not at hc hz
    rcases ho with h' | h'
    · have e1 : x₁ = 1 := le_antisymm u1 h'
      have hq1 := b₁ e1
      subst e1 hq1
      have : 1 ≤ 1 / x₂ := by rw [le_div_iff₀ hz.2]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
    · have e2 : x₂ = 1 := le_antisymm u2 h'
      have hq1 := b₂ e2
      subst e2 hq1
      have : 1 ≤ 1 / x₁ := by rw [le_div_iff₀ hz.1]; linarith
      simp only [B]; norm_num
      rw [one_div] at this
      nlinarith
  · push Not at hc hz ho
    set U := (1 - x₁) / x₁ with hU
    set V := (1 - x₂) / x₂ with hV
    have hU0 : 0 < U := div_pos (by linarith) hz.1
    have hV0 : 0 < V := div_pos (by linarith) hz.2
    have n1 : x₁ ≠ 0 := hz.1.ne'
    have n2 : x₂ ≠ 0 := hz.2.ne'
    have n3 : 1 - x₁ ≠ 0 := by linarith [ho.1]
    have n4 : 1 - x₂ ≠ 0 := by linarith [ho.2]
    have hB1 : B x₁ q = q * (1 + U) + (1 - q) * (1 + 1 / U) := by
      simp only [B, hU]; field_simp; ring
    have hB2 : B x₂ q = q * (1 + V) + (1 - q) * (1 + 1 / V) := by
      simp only [B, hV]; field_simp; ring
    rw [hB1, hB2]
    have c1 := core h0 h1 hU0 hV0
    have c2 := core' h0 h1 hU0 hV0
    set r := U ^ α * V ^ α
    have hr : 0 ≤ r := by positivity
    have e : 1 - 1 / (1 + r) = r / (1 + r) := by field_simp; ring
    set f := 1 / (1 + r)
    have conv : (f - q) ^ 2 = (1 - q) * f ^ 2 + q * (1 - f) ^ 2 - q * (1 - q) := by ring
    rw [conv, e]
    rw [e] at conv
    nlinarith [mul_le_mul_of_nonneg_left c1 lq, mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 uq),
      mul_nonneg lq (sub_nonneg.2 uq)]

section Gen
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma iSup_min_mul (a b : ℝ) (hb : 0 ≤ b) :
    ⨆ n : ℕ, ENNReal.ofReal (min a n * b) = ENNReal.ofReal (a * b) := by
  apply le_antisymm
  · exact iSup_le fun n =>
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hb)
  · refine le_iSup_of_le ⌈a⌉₊ ?_
    rw [min_eq_left (Nat.le_ceil a)]

lemma int_mul_condExp_gen (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {g : Ω → ℝ} (hg : Integrable g μ)
    (h : Ω → ℝ) (hh : StronglyMeasurable[m] h) (C : ℝ) (hb : ∀ᵐ p ∂μ, ‖h p‖ ≤ C) :
    ∫ p, h p * μ[g|m] p ∂μ = ∫ p, h p * g p ∂μ := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hh hg C hb
  calc ∫ p, h p * μ[g|m] p ∂μ = ∫ p, μ[h * g|m] p ∂μ := integral_congr_ae e.symm
    _ = ∫ p, (h * g) p ∂μ := integral_condExp hm
    _ = _ := rfl

/-- `E[q/x] ≤ 1` for the forecasts `x = E[g|m]`, `q = E[g|m']`, `m ⊆ m'`, `g ≥ 0`. -/
lemma key (m m' : MeasurableSpace Ω) (hm : m ≤ m') (hm' : m' ≤ mΩ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ᵐ p ∂μ, 0 ≤ g p) :
    ∫⁻ p, ENNReal.ofReal (μ[g|m'] p / μ[g|m] p) ∂μ ≤ 1 := by
  letI : MeasurableSpace Ω := mΩ
  have hm0 : m ≤ mΩ := hm.trans hm'
  have hx0 : ∀ᵐ p ∂μ, 0 ≤ μ[g|m] p := condExp_nonneg hg0
  have hq0 : ∀ᵐ p ∂μ, 0 ≤ μ[g|m'] p := condExp_nonneg hg0
  have xsm : StronglyMeasurable[m] (μ[g|m]) := stronglyMeasurable_condExp
  have qsm : StronglyMeasurable[m'] (μ[g|m']) := stronglyMeasurable_condExp
  set x := μ[g|m] with hx
  set q := μ[g|m'] with hq
  let h : ℕ → Ω → ℝ := fun n p => min (x p)⁻¹ n
  have hsm : ∀ n, StronglyMeasurable[m] (h n) := fun n =>
    (xsm.measurable.inv.min measurable_const).stronglyMeasurable
  have hnn : ∀ n, ∀ᵐ p ∂μ, 0 ≤ h n p := fun n => by
    filter_upwards [hx0] with p hp
    exact le_min (inv_nonneg.2 hp) n.cast_nonneg
  have hb : ∀ n, ∀ᵐ p ∂μ, ‖h n p‖ ≤ n := fun n => by
    filter_upwards [hnn n] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg hp]; exact min_le_right _ _
  have hint : ∀ n, ∫ p, h n p * q p ∂μ ≤ 1 := fun n => by
    rw [hq, int_mul_condExp_gen m' hm' hg (h n) ((hsm n).mono hm) n (hb n),
      ← int_mul_condExp_gen m hm0 hg (h n) (hsm n) n (hb n), ← hx]
    calc ∫ p, h n p * x p ∂μ ≤ ∫ _p, (1:ℝ) ∂μ := by
          refine integral_mono_ae ?_ (integrable_const _) ?_
          · exact integrable_condExp.bdd_mul ((hsm n).mono hm0).aestronglyMeasurable (hb n)
          · filter_upwards [hx0] with p hp
            rcases hp.eq_or_lt with h0 | hpos
            · rw [← h0]; simp
            · calc h n p * x p ≤ (x p)⁻¹ * x p :=
                    mul_le_mul_of_nonneg_right (min_le_left _ _) hp
                _ = 1 := inv_mul_cancel₀ hpos.ne'
      _ = 1 := by simp
  let F : ℕ → Ω → ENNReal := fun n p => ENNReal.ofReal (h n p * max (q p) 0)
  have Fmeas : ∀ n, Measurable (F n) := fun n =>
    ((((hsm n).mono hm0).measurable).mul
      (((qsm.mono hm').measurable).max measurable_const)).ennreal_ofReal
  have Fmono : Monotone F := fun n k hnk p =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.2 hnk)) (le_max_right _ _))
  calc ∫⁻ p, ENNReal.ofReal (q p / x p) ∂μ = ∫⁻ p, ⨆ n, F n p ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hq0] with p hp
        simp only [F, h]
        rw [iSup_min_mul _ _ (le_max_right _ _), max_eq_left hp, div_eq_inv_mul]
    _ = ⨆ n, ∫⁻ p, F n p ∂μ := lintegral_iSup Fmeas Fmono
    _ ≤ 1 := by
        refine iSup_le fun n => ?_
        have i1 : Integrable (fun p => h n p * q p) μ :=
          integrable_condExp.bdd_mul ((hsm n).mono hm0).aestronglyMeasurable (hb n)
        have e : ∫⁻ p, F n p ∂μ = ∫⁻ p, ENNReal.ofReal (h n p * q p) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hq0] with p hp
          simp only [F]; rw [max_eq_left hp]
        rw [e, ← ofReal_integral_eq_lintegral_ofReal i1
          (by filter_upwards [hnn n, hq0] with p h1 h2; exact mul_nonneg h1 h2)]
        exact ENNReal.ofReal_le_one.2 (hint n)

/-- `x = E[g|m] = 0` forces `q = E[g|m'] = 0` almost surely. -/
lemma zero_of_zero (m m' : MeasurableSpace Ω) (hm : m ≤ m') (hm' : m' ≤ mΩ) {g : Ω → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ᵐ p ∂μ, 0 ≤ g p) :
    ∀ᵐ p ∂μ, μ[g|m] p = 0 → μ[g|m'] p = 0 := by
  letI : MeasurableSpace Ω := mΩ
  have hm0 := hm.trans hm'
  set S := {p | μ[g|m] p = 0} with hSdef
  have hS : MeasurableSet[m] S :=
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := g)).measurable (measurableSet_singleton 0)
  have hS0 : MeasurableSet S := hm0 _ hS
  have e1 : ∫ p in S, μ[g|m'] p ∂μ = ∫ p in S, g p ∂μ := setIntegral_condExp hm' hg (hm _ hS)
  have e2 : ∫ p in S, μ[g|m] p ∂μ = ∫ p in S, g p ∂μ := setIntegral_condExp hm0 hg hS
  have e3 : ∫ p in S, μ[g|m] p ∂μ = 0 := by
    rw [setIntegral_congr_fun hS0 (g := fun _ => (0:ℝ)) (fun p hp => hp)]; simp
  have hz : ∫ p in S, μ[g|m'] p ∂μ = 0 := by rw [e1, ← e2, e3]
  have hnn : 0 ≤ᵐ[μ.restrict S] μ[g|m'] := ae_restrict_of_ae (condExp_nonneg hg0)
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae hnn integrable_condExp.integrableOn).1 hz
  rw [Filter.EventuallyEq, ae_restrict_iff' hS0] at h2
  filter_upwards [h2] with p hp h0 using hp h0

end Gen

lemma measurable_B : Measurable (fun z : ℝ × ℝ => B z.1 z.2) := by
  unfold B; fun_prop

/-- per-expert facts: integrability of the multiplier, its mean, and correctness at extreme reports -/
lemma expert (I : Instance.{u}) (m : MeasurableSpace (Bool × I.S₁ × I.S₂)) (hm : m ≤ I.sigma₁₂) :
    Integrable (fun p => B (condExp m I.law I.theta p) (I.bayes p)) I.law ∧
    ∫ p, B (condExp m I.law I.theta p) (I.bayes p) ∂I.law ≤ 2 ∧
    (∀ᵐ p ∂I.law, condExp m I.law I.theta p = 0 → I.bayes p = 0) ∧
    (∀ᵐ p ∂I.law, condExp m I.law I.theta p = 1 → I.bayes p = 1) := by
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  have hm0 : m ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) :=
    hm.trans I.sigma₁₂_le
  have hθ0 : ∀ᵐ p ∂I.law, 0 ≤ I.theta p := ae_of_all _ fun p => (I.theta_mem p).1
  have i1 : Integrable (fun p => 1 - I.theta p) I.law :=
    (integrable_const _).sub I.integrable_theta
  have h1θ0 : ∀ᵐ p ∂I.law, 0 ≤ 1 - I.theta p :=
    ae_of_all _ fun p => sub_nonneg.2 (I.theta_mem p).2
  have flip : ∀ (m₁ : MeasurableSpace (Bool × I.S₁ × I.S₂)),
      m₁ ≤ (Prod.instMeasurableSpace : MeasurableSpace (Bool × I.S₁ × I.S₂)) →
      condExp m₁ I.law (fun p => 1 - I.theta p) =ᵐ[I.law] fun p => 1 - condExp m₁ I.law I.theta p := by
    intro m₁ hm₁
    have e := condExp_sub (m := m₁) (integrable_const (1:ℝ)) I.integrable_theta
    rw [condExp_const hm₁] at e
    exact e
  have fx := flip m hm0
  have fq := flip I.sigma₁₂ I.sigma₁₂_le
  have xm := I.condExp_theta_mem m hm0
  have qm := I.condExp_theta_mem _ I.sigma₁₂_le
  have KA := key m I.sigma₁₂ hm I.sigma₁₂_le I.integrable_theta hθ0
  have KB : ∫⁻ p, ENNReal.ofReal ((1 - I.bayes p) / (1 - condExp m I.law I.theta p)) ∂I.law ≤ 1 := by
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (key m I.sigma₁₂ hm I.sigma₁₂_le i1 h1θ0)
    filter_upwards [fx, fq] with p h1 h2
    rw [h1, h2]; rfl
  have ZA := zero_of_zero m I.sigma₁₂ hm I.sigma₁₂_le I.integrable_theta hθ0
  have ZB := zero_of_zero m I.sigma₁₂ hm I.sigma₁₂_le i1 h1θ0
  have xsm : Measurable (condExp m I.law I.theta) :=
    (stronglyMeasurable_condExp.mono hm0).measurable
  have qsm : Measurable I.bayes := (stronglyMeasurable_condExp.mono I.sigma₁₂_le).measurable
  have Bm : Measurable (fun p => B (condExp m I.law I.theta p) (I.bayes p)) :=
    measurable_B.comp (xsm.prodMk qsm)
  have Bnn : 0 ≤ᵐ[I.law] fun p => B (condExp m I.law I.theta p) (I.bayes p) := by
    filter_upwards [xm, qm] with p h1 h2
    have h2' : I.bayes p ∈ Set.Icc (0:ℝ) 1 := h2
    unfold B
    exact add_nonneg (div_nonneg h2'.1 h1.1) (div_nonneg (by linarith [h2'.2]) (by linarith [h1.2]))
  have L : ∫⁻ p, ENNReal.ofReal (B (condExp m I.law I.theta p) (I.bayes p)) ∂I.law ≤ 2 := by
    calc ∫⁻ p, ENNReal.ofReal (B (condExp m I.law I.theta p) (I.bayes p)) ∂I.law
        ≤ ∫⁻ p, (ENNReal.ofReal (I.bayes p / condExp m I.law I.theta p)
            + ENNReal.ofReal ((1 - I.bayes p) / (1 - condExp m I.law I.theta p))) ∂I.law :=
          lintegral_mono fun p => ENNReal.ofReal_add_le
      _ = ∫⁻ p, ENNReal.ofReal (I.bayes p / condExp m I.law I.theta p) ∂I.law
            + ∫⁻ p, ENNReal.ofReal ((1 - I.bayes p) / (1 - condExp m I.law I.theta p)) ∂I.law :=
          lintegral_add_left ((qsm.div xsm).ennreal_ofReal) _
      _ ≤ 1 + 1 := add_le_add KA KB
      _ = 2 := by norm_num
  have Bint : Integrable (fun p => B (condExp m I.law I.theta p) (I.bayes p)) I.law :=
    (lintegral_ofReal_ne_top_iff_integrable Bm.aestronglyMeasurable Bnn).1
      (ne_top_of_le_ne_top (by norm_num) L)
  refine ⟨Bint, ?_, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae Bnn Bm.aestronglyMeasurable]
    have : (2 : ENNReal).toReal = 2 := by norm_num
    rw [← this]
    exact ENNReal.toReal_mono (by norm_num) L
  · exact ZA
  · filter_upwards [ZB, fx, fq] with p h h1 h2 hx
    rw [h1, h2] at h
    have := h (by simp [hx])
    change condExp I.sigma₁₂ I.law I.theta p = 1
    linarith

/-- On every information structure, `f_α` with `0 ≤ α ≤ 1/2` has regret at most `1/4`. -/
lemma regret_le (I : Instance.{u}) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1 / 2) :
    regret (fAlpha α) I ≤ 1 / 4 := by
  obtain ⟨hagg, hmeas, -⟩ := fAlpha_admissible.{u} α
  rw [lemma_2_1 _ hagg hmeas I]
  let _ : MeasurableSpace (Bool × I.S₁ × I.S₂) := Prod.instMeasurableSpace
  obtain ⟨Bi1, BI1, Z1, O1⟩ := expert I I.sigma₁ I.sigma₁_le_sigma₁₂
  obtain ⟨Bi2, BI2, Z2, O2⟩ := expert I I.sigma₂ I.sigma₂_le_sigma₁₂
  have m1 : ∀ᵐ p ∂I.law, I.report₁ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁_le
  have m2 : ∀ᵐ p ∂I.law, I.report₂ p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₂_le
  have mb : ∀ᵐ p ∂I.law, I.bayes p ∈ Icc (0:ℝ) 1 := I.condExp_theta_mem _ I.sigma₁₂_le
  have J : Integrable (fun p => 1 / 4 - α + α / 4 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p))) I.law :=
    (integrable_const _).add ((Bi1.add Bi2).const_mul _)
  have key2 : ∫ p, (fAlpha α (I.report₁ p) (I.report₂ p) - I.bayes p) ^ 2 ∂I.law
      ≤ ∫ p, (1 / 4 - α + α / 4 * (B (I.report₁ p) (I.bayes p)
          + B (I.report₂ p) (I.bayes p))) ∂I.law := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) J ?_
    filter_upwards [m1, m2, mb, Z1, O1, Z2, O2] with p y1 y2 y3 z1 o1 z2 o2
    have := pt h0 h1 y1 y2 y3 z1 o1 z2 o2
    linarith
  have Bi1' : Integrable (fun p => B (I.report₁ p) (I.bayes p)) I.law := Bi1
  have Bi2' : Integrable (fun p => B (I.report₂ p) (I.bayes p)) I.law := Bi2
  have J' : Integrable (fun p => α / 4 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p))) I.law := (Bi1'.add Bi2').const_mul _
  have s1 : ∫ p, (1 / 4 - α + α / 4 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p))) ∂I.law
      = ∫ _p, (1 / 4 - α) ∂I.law + ∫ p, α / 4 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p)) ∂I.law := integral_add (integrable_const _) J'
  have s2 : ∫ p, α / 4 * (B (I.report₁ p) (I.bayes p) + B (I.report₂ p) (I.bayes p)) ∂I.law
      = α / 4 * ∫ p, (B (I.report₁ p) (I.bayes p) + B (I.report₂ p) (I.bayes p)) ∂I.law :=
    integral_const_mul _ _
  have s3 : ∫ p, (B (I.report₁ p) (I.bayes p) + B (I.report₂ p) (I.bayes p)) ∂I.law
      = ∫ p, B (I.report₁ p) (I.bayes p) ∂I.law + ∫ p, B (I.report₂ p) (I.bayes p) ∂I.law :=
    integral_add Bi1' Bi2'
  have e : ∫ p, (1 / 4 - α + α / 4 * (B (I.report₁ p) (I.bayes p)
      + B (I.report₂ p) (I.bayes p))) ∂I.law
      = 1 / 4 - α + α / 4 * (∫ p, B (I.report₁ p) (I.bayes p) ∂I.law
        + ∫ p, B (I.report₂ p) (I.bayes p) ∂I.law) := by
    rw [s1, s2, s3, integral_const]; simp
  have BI1' : ∫ p, B (I.report₁ p) (I.bayes p) ∂I.law ≤ 2 := BI1
  have BI2' : ∫ p, B (I.report₂ p) (I.bayes p) ∂I.law ≤ 2 := BI2
  rw [e] at key2
  have : α / 4 * (∫ p, B (I.report₁ p) (I.bayes p) ∂I.law
        + ∫ p, B (I.report₂ p) (I.bayes p) ∂I.law) ≤ α := by nlinarith
  linarith

end LowAlpha

theorem RegGen_fAlpha_small_eq_aux (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) (1 / 2)) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · exact iSup₂_le fun I _ => EReal.coe_le_coe_iff.2 (LowAlpha.regret_le I hα.1 hα.2)
  · rw [← corollary_4_2.{u}.1]
    exact iInf_le (fun f : {f : ℝ → ℝ → ℝ // IsAggFn f} => RegGen.{u} f.1)
      ⟨_, (fAlpha_admissible.{u} α).1⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) (1 / 2)) :
    RegGen.{u} (fAlpha α) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_fAlpha_small_eq_aux α hα
