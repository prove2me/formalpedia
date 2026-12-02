-- Prove2me | solution 1 for UnknownLoads.Refined.lemma_22
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:22:58.685246+00:00
-- url     : https://prove2.me/submissions/69058479-7381-4b86-a35b-7adc3443e37e

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_36.hex_77.Thm_UnknownLoads_Refined_cadlag_integrableOn


open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined.Ev

open UnknownLoads.Refined

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

lemma lam_int (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    IntervalIntegrable D.lam volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  refine Measure.integrableOn_of_bounded (M := D.C) (by simp)
    D.lam_measurable.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc (fun r hr => ?_)
  have h0 := D.lam_nonneg r ⟨hs.trans hr.1, hr.2.trans ht⟩
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact D.lam_le r ⟨hs.trans hr.1, hr.2.trans ht⟩

lemma cumRate_nonneg (D : LoadData) {s : ℝ} (hs : 0 ≤ s) (hsT : s ≤ D.T) : 0 ≤ D.cumRate s := by
  unfold LoadData.cumRate
  exact intervalIntegral.integral_nonneg hs (fun x hx => D.lam_nonneg x ⟨hx.1, hx.2.trans hsT⟩)

lemma cumRate_sub (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s = ∫ x in s..t, D.lam x := by
  unfold LoadData.cumRate
  rw [← intervalIntegral.integral_add_adjacent_intervals (lam_int D le_rfl hs (hst.trans ht))
    (lam_int D hs hst ht)]
  ring

lemma cumRate_mono (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate s ≤ D.cumRate t := by
  have h := cumRate_sub D hs hst ht
  have : 0 ≤ ∫ x in s..t, D.lam x :=
    intervalIntegral.integral_nonneg hst (fun x hx => D.lam_nonneg x ⟨hs.trans hx.1, hx.2.trans ht⟩)
  linarith

lemma cumRate_lip (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    D.cumRate t - D.cumRate s ≤ D.C * (t - s) := by
  rw [cumRate_sub D hs hst ht]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := D.C)
    (f := D.lam) (fun x hx => by
      rw [uIoc_of_le hst] at hx
      have h0 := D.lam_nonneg x ⟨hs.trans hx.1.le, hx.2.trans ht⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact D.lam_le x ⟨hs.trans hx.1.le, hx.2.trans ht⟩)
  rw [abs_of_nonneg (by linarith)] at this
  exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact this)

section prim

variable (prim : Primitives D Ω P) (n : ℕ) (ω : Ω)

lemma N_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    prim.arrivals n ω s ≤ prim.arrivals n ω t := by
  unfold Primitives.arrivals
  exact (prim.N 0).mono ω (mul_nonneg n.cast_nonneg (cumRate_nonneg D hs (hst.trans ht)))
    (mul_le_mul_of_nonneg_left (cumRate_mono D hs hst ht) n.cast_nonneg)

/-- Right-continuity of the arrival process: it is locally constant to the right. -/
lemma N_right {τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ D.T → prim.arrivals n ω r = prim.arrivals n ω τ := by
  set x0 := (n : ℝ) * D.cumRate τ with hx0
  have hx0nn : 0 ≤ x0 := mul_nonneg n.cast_nonneg (cumRate_nonneg D hτ hτT.le)
  have hrc := (prim.N 0).rightContinuous ω x0 hx0nn
  have hev : ∀ᶠ x in 𝓝[≥] x0, (prim.N 0).count x ω = (prim.N 0).count x0 ω := by
    have : Tendsto (fun s => (prim.N 0).count s ω) (𝓝[≥] x0)
        (𝓝 ((prim.N 0).count x0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hC0 : 0 ≤ D.C :=
    (D.lam_nonneg 0 ⟨le_rfl, D.T_pos.le⟩).trans (D.lam_le 0 ⟨le_rfl, D.T_pos.le⟩)
  have hden : 0 < (n : ℝ) * D.C + 1 := by positivity
  refine ⟨(u - x0) / ((n : ℝ) * D.C + 1), div_pos (sub_pos.mpr hu) hden, ?_⟩
  intro r hr hrT
  have h1 := cumRate_lip D hτ hr.1 hrT
  have h2 := cumRate_mono D hτ hr.1 hrT
  have h3 : r - τ < (u - x0) / ((n : ℝ) * D.C + 1) := by linarith [hr.2]
  rw [lt_div_iff₀ hden] at h3
  have hx : (n : ℝ) * D.cumRate r ∈ Ico x0 u := by
    constructor
    · exact mul_le_mul_of_nonneg_left h2 n.cast_nonneg
    · have : (n : ℝ) * (D.cumRate r - D.cumRate τ) ≤ (n : ℝ) * (D.C * (r - τ)) :=
        mul_le_mul_of_nonneg_left h1 n.cast_nonneg
      have h4 : (n : ℝ) * (D.C * (r - τ)) ≤ ((n : ℝ) * D.C + 1) * (r - τ) := by
        nlinarith [hr.1]
      linarith
  unfold Primitives.arrivals
  exact hsub hx

end prim

/-- An `ℕ`-valued nondecreasing bounded function on `[0, t)` is eventually constant near `t⁻`. -/
lemma evconst (f : ℝ → ℕ) {t : ℝ} (ht : 0 < t) (M : ℕ)
    (hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s')
    (hb : ∀ s, 0 ≤ s → s < t → f s ≤ M) :
    ∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, f s = f s0 := by
  have hne : (f '' Ico 0 t).Nonempty := ⟨f 0, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd : BddAbove (f '' Ico 0 t) := ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hb s hs.1 hs.2⟩
  obtain ⟨s0, hs0, hfs0⟩ := Nat.sSup_mem hne hbdd
  refine ⟨s0, hs0, fun s hs => le_antisymm ?_ (hmono s0 s hs0.1 hs.1 hs.2)⟩
  rw [hfs0]
  exact le_csSup hbdd ⟨s, ⟨hs0.1.trans hs.1, hs.2⟩, rfl⟩

section sys

variable (sys : System D Ω P α) (n : ℕ) (ω : Ω)

/-- The departure count `n𝒟ₙ(t, i)` as a natural number. -/
noncomputable def Dc (i : ℕ) (s : ℝ) : ℕ :=
  if i = 0 then 0 else
    (sys.N i).count ((n : ℝ) * ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))) ω

lemma dep_eq (i : ℕ) (s : ℝ) : sys.dep n ω s i = (1 / (n : ℝ)) * (Dc sys n ω i s : ℝ) := by
  unfold System.dep Primitives.departureProc Dc
  split_ifs <;> simp

variable {sys n ω}

lemma q_int (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IntegrableOn (fun r => sys.q n ω r i) (Icc 0 D.T) := by
  refine cadlag_integrableOn _ D.T (hsol.1 i) 1 (fun t ht => ?_)
  have := (hsol.2.2.1 t ht).2.1 i
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma Dc_mono (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) : Dc sys n ω i s ≤ Dc sys n ω i t := by
  unfold Dc
  split_ifs with hi
  · exact le_rfl
  · set g : ℝ → ℝ := fun r => D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1)) with hg
    have hgnn : ∀ r ∈ Icc 0 D.T, 0 ≤ g r := by
      intro r hr
      have hQ := hsol.2.2.1 r hr
      have := hQ.2.2 i
      have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
      exact mul_nonneg hmi (by linarith)
    have hgint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D.T → IntervalIntegrable g volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha hb)
      have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha hb)
      exact (h1.sub h2).const_mul _
    have h0 : 0 ≤ ∫ r in (0 : ℝ)..s, g r :=
      intervalIntegral.integral_nonneg hs (fun r hr => hgnn r ⟨hr.1, hr.2.trans (hst.trans ht)⟩)
    have h1 : ∫ r in (0 : ℝ)..t, g r = (∫ r in (0 : ℝ)..s, g r) + ∫ r in s..t, g r :=
      (intervalIntegral.integral_add_adjacent_intervals (hgint 0 s le_rfl hs (hst.trans ht))
        (hgint s t hs hst ht)).symm
    have h2 : 0 ≤ ∫ r in s..t, g r :=
      intervalIntegral.integral_nonneg hst (fun r hr => hgnn r ⟨hs.trans hr.1, hr.2.trans ht⟩)
    apply (sys.N i).mono ω (mul_nonneg n.cast_nonneg h0)
    apply mul_le_mul_of_nonneg_left _ n.cast_nonneg
    simp only [hg] at h1 h2 h0 ⊢
    linarith

lemma arr_congr {s t : ℝ} (h : sys.arrivals n ω s = sys.arrivals n ω t) (i : ℕ) :
    sys.arr n ω s i = sys.arr n ω t i := by
  unfold System.arr Primitives.arrivalProc
  rw [h]

lemma arr_succ {s t : ℝ} (h : sys.arrivals n ω t = sys.arrivals n ω s + 1) (i : ℕ) (hi : i ≠ 0) :
    sys.arr n ω t i = sys.arr n ω s i + (1 / (n : ℝ)) *
      route D.Δ (sys.U (sys.arrivals n ω t) ω)
        (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω (sys.arrivals n ω t)))
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω (sys.arrivals n ω t))) i := by
  unfold System.arr Primitives.arrivalProc
  simp only [hi, if_false]
  rw [h, Finset.sum_Icc_succ_top (by omega), mul_add]

lemma ell_congr (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) (h : sys.arrivals n ω s = sys.arrivals n ω t) :
    sys.ℓ n ω s = sys.ℓ n ω t := by
  have h1 := hsol.2.2.2.2 s hs
  have h2 := hsol.2.2.2.2 t ht
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

/-- Between arrivals the threshold is constant and the occupancy can only decrease. -/
lemma no_arrival (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) (h : sys.arrivals n ω s = sys.arrivals n ω t) :
    sys.ℓ n ω t = sys.ℓ n ω s ∧ ∀ i, sys.q n ω t i ≤ sys.q n ω s i := by
  have hsT : s ∈ Icc 0 D.T := ⟨hs, hst.trans ht⟩
  have htT : t ∈ Icc 0 D.T := ⟨hs.trans hst, ht⟩
  refine ⟨(ell_congr hsol hsT htT h).symm, fun i => ?_⟩
  have e1 := hsol.2.2.2.1 s hsT i
  have e2 := hsol.2.2.2.1 t htT i
  have ha := arr_congr (sys := sys) h i
  have hd := Dc_mono hsol i hs hst ht
  have hd' : sys.dep n ω s i ≤ sys.dep n ω t i := by
    rw [dep_eq, dep_eq]
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast hd)
    positivity
  unfold System.arr at ha
  unfold System.dep at hd'
  linarith

/-- Near `t⁻`, the arrival count, the threshold, and a given coordinate of the occupancy and of
the departure count are constant, equal to their left limits. -/
lemma left_const (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 D.T) (i : ℕ) :
    ∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, sys.arrivals n ω s = sys.arrivals n ω s0 ∧
      Dc sys n ω i s = Dc sys n ω i s0 ∧ sys.q n ω s i = Primitives.qLeft (sys.q n ω) t i ∧
      sys.ℓ n ω s = Function.leftLim (sys.ℓ n ω) t ∧ sys.q n ω s i = sys.q n ω s0 i := by
  set f : ℝ → ℕ := fun s => sys.arrivals n ω s + Dc sys n ω i s with hf
  have hmono : ∀ s s', 0 ≤ s → s ≤ s' → s' < t → f s ≤ f s' := fun s s' hs hss' hs' =>
    add_le_add (N_mono sys.toPrimitives n ω hs hss' (hs'.le.trans ht.2))
      (Dc_mono hsol i hs hss' (hs'.le.trans ht.2))
  obtain ⟨s0, hs0, hc⟩ := evconst f ht.1 (f t) hmono
    (fun s hs hst => add_le_add (N_mono sys.toPrimitives n ω hs hst.le ht.2)
      (Dc_mono hsol i hs hst.le ht.2))
  have hboth : ∀ s ∈ Ico s0 t, sys.arrivals n ω s = sys.arrivals n ω s0 ∧
      Dc sys n ω i s = Dc sys n ω i s0 := by
    intro s hs
    have e := hc s hs
    have a1 := N_mono sys.toPrimitives n ω hs0.1 hs.1 (hs.2.le.trans ht.2)
    have a2 := Dc_mono hsol i hs0.1 hs.1 (hs.2.le.trans ht.2)
    simp only [hf] at e
    constructor <;> omega
  have hq : ∀ s ∈ Ico s0 t, sys.q n ω s i = sys.q n ω s0 i := by
    intro s hs
    obtain ⟨h1, h2⟩ := hboth s hs
    have hsT : s ∈ Icc 0 D.T := ⟨hs0.1.trans hs.1, hs.2.le.trans ht.2⟩
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
    rw [hsol.2.2.2.1 s hsT i, hsol.2.2.2.1 s0 hs0T i]
    have := arr_congr (sys := sys) h1 i
    unfold System.arr at this
    rw [this]
    have e1 := dep_eq sys n ω i s
    have e2 := dep_eq sys n ω i s0
    unfold System.dep at e1 e2
    rw [e1, e2, h2]
  have hℓ : ∀ s ∈ Ico s0 t, sys.ℓ n ω s = sys.ℓ n ω s0 := fun s hs =>
    ell_congr hsol ⟨hs0.1.trans hs.1, hs.2.le.trans ht.2⟩ ⟨hs0.1, hs0.2.le.trans ht.2⟩
      (hboth s hs).1
  have hmem : Ico s0 t ∈ 𝓝[<] t := Ico_mem_nhdsLT hs0.2
  have hqL : Primitives.qLeft (sys.q n ω) t i = sys.q n ω s0 i := by
    unfold Primitives.qLeft
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem hmem (fun s hs => (hq s hs).symm))
  have hℓL : Function.leftLim (sys.ℓ n ω) t = sys.ℓ n ω s0 := by
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem hmem (fun s hs => (hℓ s hs).symm))
  refine ⟨s0, hs0, fun s hs => ⟨(hboth s hs).1, (hboth s hs).2, ?_, ?_, hq s hs⟩⟩
  · rw [hqL]; exact hq s hs
  · rw [hℓL]; exact hℓ s hs

end sys

section jump

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma route_01 (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) :
    route Δ u q ℓ i = 0 ∨ route Δ u q ℓ i = 1 := by
  unfold route; split_ifs <;> simp

lemma route_nonneg (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) : 0 ≤ route Δ u q ℓ i := by
  rcases route_01 Δ u q ℓ i with h | h <;> rw [h] <;> norm_num

lemma route_le_one (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) (ℓ i : ℕ) : route Δ u q ℓ i ≤ 1 := by
  rcases route_01 Δ u q ℓ i with h | h <;> rw [h] <;> norm_num

/-- The left limit of the occupancy is an occupancy state. -/
lemma qLeft_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {t : ℝ}
    (ht : t ∈ Ioc 0 D.T) : Primitives.qLeft (sys.q n ω) t ∈ OccupancySpace := by
  have key : ∀ i j : ℕ, ∃ s ∈ Icc 0 D.T, sys.q n ω s i = Primitives.qLeft (sys.q n ω) t i ∧
      sys.q n ω s j = Primitives.qLeft (sys.q n ω) t j := by
    intro i j
    obtain ⟨s1, hs1, h1⟩ := left_const hsol ht i
    obtain ⟨s2, hs2, h2⟩ := left_const hsol ht j
    refine ⟨max s1 s2, ⟨le_max_of_le_left hs1.1, (max_lt hs1.2 hs2.2).le.trans ht.2⟩,
      (h1 _ ⟨le_max_left _ _, max_lt hs1.2 hs2.2⟩).2.2.1,
      (h2 _ ⟨le_max_right _ _, max_lt hs1.2 hs2.2⟩).2.2.1⟩
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨s, hs, h1, -⟩ := key 0 0
    rw [← h1]; exact (hsol.2.2.1 s hs).1
  · obtain ⟨s, hs, h1, -⟩ := key i i
    rw [← h1]; exact (hsol.2.2.1 s hs).2.1 i
  · obtain ⟨s, hs, h1, h2⟩ := key (i + 1) i
    rw [← h1, ← h2]; exact (hsol.2.2.1 s hs).2.2 i

/-- The jump of the system at an arrival epoch `t`. -/
lemma arrival_jump (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t) :
    1 ≤ sys.arrivals n ω t ∧ sys.jumpTime n ω (sys.arrivals n ω t) = t ∧
    (∃ s0 ∈ Ico 0 t, ∀ s ∈ Ico s0 t, sys.arrivals n ω s + 1 = sys.arrivals n ω t) ∧
    (∀ i, i ≠ 0 → sys.q n ω t i = Primitives.qLeft (sys.q n ω) t i + (1 / (n : ℝ)) *
      route D.Δ (sys.U (sys.arrivals n ω t) ω) (Primitives.qLeft (sys.q n ω) t)
        (Function.leftLim (sys.ℓ n ω) t) i) ∧
    (sys.ℓ n ω t : ℝ) = ((Function.leftLim (sys.ℓ n ω) t : ℕ) : ℝ) + (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t) = 1 ∧
            (n : ℝ) * Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) ≥
              (n : ℝ) - 1 then (1 : ℝ) else 0) -
        (if Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t) ≤ α n
          then (1 : ℝ) else 0)) := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol ht 0
  set m := sys.arrivals n ω s0 with hm
  have hNl : Function.leftLim (fun s => (sys.arrivals n ω s : ℝ)) t = m := by
    apply leftLim_eq_of_tendsto
    exact tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs0.2)
      (fun s hs => by simp only; rw [(h0 s hs).1]))
  have hsimpt := hsimp t ht
  have hj1 := hsimpt.1
  unfold jumpAt at hj1
  rw [hNl] at hj1
  have hlt := harr s0 hs0
  have hNt : sys.arrivals n ω t = m + 1 := by
    have : (sys.arrivals n ω t : ℝ) ≤ m + 1 := by linarith
    have h2 : sys.arrivals n ω t ≤ m + 1 := by exact_mod_cast this
    omega
  have hjt : sys.jumpTime n ω (sys.arrivals n ω t) = t := by
    unfold Primitives.jumpTime
    rw [if_neg (by omega)]
    apply le_antisymm
    · exact csInf_le ⟨0, fun s hs => hs.1⟩ ⟨ht.1.le, le_rfl⟩
    · refine le_csInf ⟨t, ht.1.le, le_rfl⟩ (fun s hs => ?_)
      by_contra hst
      push Not at hst
      have := harr s ⟨hs.1, hst⟩
      have h2 : sys.arrivals n ω t ≤ sys.arrivals n ω s := hs.2
      omega
  have hNjump : jumpAt (fun s => (sys.arrivals n ω s : ℝ)) t ≠ 0 := by
    unfold jumpAt; rw [hNl]; simp only; rw [hNt]; push_cast; norm_num
  have hDnj : ∀ i, jumpAt (fun s => (n : ℝ) * sys.dep n ω s i) t = 0 :=
    hsimpt.2.2.1.resolve_left hNjump
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by omega, hjt, ⟨s0, hs0, fun s hs => by rw [(h0 s hs).1, hNt]⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨s1, hs1, h1⟩ := left_const hsol ht i
    set s' := max s0 s1 with hs'
    have hs'm : s' ∈ Ico s1 t := ⟨le_max_right _ _, max_lt hs0.2 hs1.2⟩
    have hs'0 : s' ∈ Ico s0 t := ⟨le_max_left _ _, max_lt hs0.2 hs1.2⟩
    have hNs' : sys.arrivals n ω t = sys.arrivals n ω s' + 1 := by
      rw [(h0 s' hs'0).1, hNt]
    -- no departure at `t`
    have hdep : sys.dep n ω t i = sys.dep n ω s' i := by
      have hj := hDnj i
      unfold jumpAt at hj
      have hL : Function.leftLim (fun s => (n : ℝ) * sys.dep n ω s i) t =
          (n : ℝ) * sys.dep n ω s1 i := by
        apply leftLim_eq_of_tendsto
        refine tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs1.2)
          (fun s hs => ?_))
        simp only
        rw [dep_eq, dep_eq, (h1 s hs).2.1]
      rw [hL] at hj
      have e2 : sys.dep n ω s' i = sys.dep n ω s1 i := by
        rw [dep_eq, dep_eq, (h1 s' hs'm).2.1]
      rw [e2]
      have : (n : ℝ) * (sys.dep n ω t i - sys.dep n ω s1 i) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have htT : t ∈ Icc 0 D.T := ⟨ht.1.le, ht.2⟩
    have hs'T : s' ∈ Icc 0 D.T := ⟨hs0.1.trans hs'0.1, hs'0.2.le.trans ht.2⟩
    have e1 := hsol.2.2.2.1 t htT i
    have e2 := hsol.2.2.2.1 s' hs'T i
    have ha := arr_succ (sys := sys) hNs' i hi
    rw [hjt] at ha
    unfold System.arr at ha
    unfold System.dep at hdep
    rw [← (h1 s' hs'm).2.2.1]
    rw [e1, e2, ha, hdep]
    ring
  · have htT : t ∈ Icc 0 D.T := ⟨ht.1.le, ht.2⟩
    have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans ht.2⟩
    have e1 := hsol.2.2.2.2 t htT
    have e2 := hsol.2.2.2.2 s0 hs0T
    rw [hNt, Finset.sum_Icc_succ_top (by omega), ← hNt, hjt] at e1
    have hl : ((Function.leftLim (sys.ℓ n ω) t : ℕ) : ℝ) = (sys.ℓ n ω s0 : ℝ) := by
      rw [(h0 s0 ⟨le_rfl, hs0.2⟩).2.2.2.1]
    rw [hl, e1, e2]
    ring

/-- Integrality: `n qₙ(t, i) ∈ ℤ`. -/
lemma q_integral (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (i : ℕ) : ∃ z : ℤ, (n : ℝ) * sys.q n ω t i = z := by
  have hnpos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨k, hk⟩ := hinit i
  have e := hsol.2.2.2.1 t ht i
  have hd := dep_eq sys n ω i t
  unfold System.dep at hd
  have harr : ∃ z : ℤ, (n : ℝ) * sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) t i = z := by
    unfold Primitives.arrivalProc
    split_ifs
    · exact ⟨0, by simp⟩
    · rw [← mul_assoc, mul_one_div_cancel hnpos, one_mul]
      refine Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = z) ?_ ⟨0, by simp⟩ ?_
      · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
      · intro j _
        rcases route_01 D.Δ (sys.U j ω) (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
          (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i with h | h
        · exact ⟨0, by rw [h]; simp⟩
        · exact ⟨1, by rw [h]; simp⟩
  obtain ⟨za, hza⟩ := harr
  refine ⟨k + za - Dc sys n ω i t, ?_⟩
  rw [e, hd, mul_sub, mul_add, hk, hza, ← mul_assoc, mul_one_div_cancel hnpos, one_mul]
  push_cast; ring

lemma qLeft_integral (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (i : ℕ) : ∃ z : ℤ, (n : ℝ) * Primitives.qLeft (sys.q n ω) t i = z := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol ht i
  rw [← (h0 s0 ⟨le_rfl, hs0.2⟩).2.2.1]
  exact q_integral hn hsol hinit ⟨hs0.1, hs0.2.le.trans ht.2⟩ i

end jump

section r2

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

/-- The first arrival after `s` (when there is one by time `t`). -/
lemma next_arrival {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T)
    (hlt : sys.arrivals n ω s < sys.arrivals n ω t) :
    ∃ τ ∈ Ioc s t, sys.arrivals n ω s < sys.arrivals n ω τ ∧
      (∀ r ∈ Ico 0 τ, sys.arrivals n ω r < sys.arrivals n ω τ) ∧
      (∀ r ∈ Ico s τ, sys.arrivals n ω r = sys.arrivals n ω s) := by
  set k := sys.arrivals n ω s + 1 with hk
  set S := {r : ℝ | 0 ≤ r ∧ k ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨hs.trans hst, hlt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  set τ := sInf S with hτ
  have hτt : τ ≤ t := csInf_le hbdd htS
  have hgt : ∀ r ∈ S, s < r := by
    intro r hr
    by_contra h
    push Not at h
    have := N_mono sys.toPrimitives n ω hr.1 h (hst.trans ht)
    have := hr.2
    omega
  have hτs : s ≤ τ := le_csInf ⟨t, htS⟩ (fun r hr => (hgt r hr).le)
  have hτ0 : 0 ≤ τ := hs.trans hτs
  -- the infimum is attained
  have hNτ : k ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : τ < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht)
      rw [this]; exact hlt
  have hτgt : s < τ := by
    rcases lt_or_eq_of_le hτs with h | h
    · exact h
    · rw [← h] at hNτ; omega
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < k := by
    intro r hr
    by_contra h
    push Not at h
    have := csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  refine ⟨τ, ⟨hτgt, hτt⟩, by omega, fun r hr => (hbelow r hr).trans_le hNτ, fun r hr => ?_⟩
  have a1 := N_mono sys.toPrimitives n ω hs hr.1 (hr.2.le.trans (hτt.trans ht))
  have a2 := hbelow r ⟨hs.trans hr.1, hr.2⟩
  omega

/-- Remark 2, one arrival: if fewer than `n` pools have at least `hₙ` tasks right before an
arrival, the same holds right after it (when `αₙ < 1 − 1/n`). -/
lemma r2_step (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t)
    (hP : Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) < 1) :
    sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  obtain ⟨-, -, -, hq, hℓ⟩ := arrival_jump hn hsol hsimp ht harr
  set Q' := Primitives.qLeft (sys.q n ω) t with hQ'
  set l' := Function.leftLim (sys.ℓ n ω) t with hl'
  set u := sys.U (sys.arrivals n ω t) ω with hu
  have hQ := qLeft_mem hsol ht
  have hΔ := D.one_le_Δ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hanti := antitone_nat_of_succ_le hQ.2.2
  by_cases hinc : Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1
  · have hndec : ¬ Q' l' ≤ α n := by rw [hinc.1]; linarith
    rw [if_pos hinc, if_neg hndec] at hℓ
    have hℓt : sys.ℓ n ω t = l' + D.Δ := by
      have : (sys.ℓ n ω t : ℝ) = ((l' + D.Δ : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rw [hℓt, hq _ (by omega)]
    have hr : route D.Δ u Q' l' (l' + D.Δ + D.Δ) = 0 := by
      unfold route
      rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by linarith [h.1])]
    rw [hr, mul_zero, add_zero]
    exact lt_of_le_of_lt (hanti (by omega)) hP
  · rw [if_neg hinc] at hℓ
    by_cases hdec : Q' l' ≤ α n
    · rw [if_pos hdec] at hℓ
      have hℓt : sys.ℓ n ω t + D.Δ = l' := by
        have : ((sys.ℓ n ω t + D.Δ : ℕ) : ℝ) = (l' : ℝ) := by push_cast; linarith
        exact_mod_cast this
      rw [hℓt, hq _ (by omega)]
      have h1 := route_le_one D.Δ u Q' l' l'
      have h2 : (1 / (n : ℝ)) * route D.Δ u Q' l' l' ≤ 1 / (n : ℝ) := by
        calc (1 / (n : ℝ)) * route D.Δ u Q' l' l' ≤ (1 / (n : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / (n : ℝ) := mul_one _
      linarith
    · rw [if_neg hdec] at hℓ
      have hℓt : sys.ℓ n ω t = l' := by
        have : (sys.ℓ n ω t : ℝ) = (l' : ℝ) := by linarith
        exact_mod_cast this
      rw [hℓt, hq _ (by omega)]
      rcases route_01 D.Δ u Q' l' (l' + D.Δ) with hr | hr
      · rw [hr, mul_zero, add_zero]; exact hP
      · -- the task went to a pool with `hₙ − 1` tasks: then `ℓ(t⁻)` was full
        have hfull : Q' l' = 1 := by
          unfold route at hr
          rw [if_neg (by omega), if_pos (by omega)] at hr
          by_contra hne
          rw [if_neg (fun h => hne h.1)] at hr
          norm_num at hr
        have hlow : (n : ℝ) * Q' (l' + D.Δ) < (n : ℝ) - 1 := by
          by_contra h; push Not at h; exact hinc ⟨hfull, h⟩
        obtain ⟨z, hz⟩ := qLeft_integral hn hsol hinit ht (l' + D.Δ)
        rw [← hQ'] at hz
        rw [hz] at hlow
        have hz2 : (z : ℝ) ≤ (n : ℝ) - 2 := by
          have : z < (n : ℤ) - 1 := by exact_mod_cast hlow
          have : z ≤ (n : ℤ) - 2 := by omega
          exact_mod_cast this
        rw [hr, mul_one]
        have : Q' (l' + D.Δ) = z / n := by rw [← hz]; field_simp
        rw [this, ← add_div, div_lt_one hnpos]
        linarith

/-- Remark 2: once fewer than `n` pools have at least `hₙ` tasks, this persists (when
`αₙ < 1 − 1/n`). -/
lemma r2 (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) :
    ∀ (d : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ D.T →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d →
      sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1 → sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hd hP
    have hmono := N_mono sys.toPrimitives n ω hs hst ht
    have heq : sys.arrivals n ω s = sys.arrivals n ω t := by omega
    obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
    rw [hℓ]; exact lt_of_le_of_lt (hq _) hP
  | succ d ih =>
    intro s t hs hst ht hd hP
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · obtain ⟨hℓ, hq⟩ := no_arrival hsol hs hst ht heq
      rw [hℓ]; exact lt_of_le_of_lt (hq _) hP
    · have hmono := N_mono sys.toPrimitives n ω hs hst ht
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ := next_arrival hs hst ht hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨hs.trans_lt hτ.1, hτ.2.trans ht⟩
      -- the property right before `τ`
      obtain ⟨s0, hs0, h0⟩ := left_const hsol hτT (Function.leftLim (sys.ℓ n ω) τ + D.Δ)
      set s' := max s0 s with hs'
      have hs'1 : s' ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
      have hs'2 : s' ∈ Ico s τ := ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩
      obtain ⟨-, -, hqs', hℓs', -⟩ := h0 s' hs'1
      obtain ⟨hℓ2, hq2⟩ := no_arrival hsol hs hs'2.1 (hs'2.2.le.trans hτT.2)
        (hconst s' hs'2).symm
      have hPm : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) < 1 := by
        rw [← hqs', ← hℓs', hℓ2]
        exact lt_of_le_of_lt (hq2 _) hP
      have hPτ := r2_step hn hsol hsimp hα hinit hτT harr hPm
      have hmono2 := N_mono sys.toPrimitives n ω (hs.trans hτ.1.le) hτ.2 ht
      exact ih (hs.trans hτ.1.le) hτ.2 ht (by omega) hPτ

end r2

section dvd

variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma ell_dvd (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hdvd : D.Δ ∣ sys.ℓInit n ω) {t : ℝ} (ht : t ∈ Icc 0 D.T) : D.Δ ∣ sys.ℓ n ω t := by
  have e := hsol.2.2.2.2 t ht
  obtain ⟨c, hc⟩ := hdvd
  have hz : ∃ z : ℤ, ∑ k ∈ Finset.Icc 1 (sys.arrivals n ω t), (D.Δ : ℝ) *
      ((if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) = 1 ∧
          (n : ℝ) * Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
              (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) ≥ (n : ℝ) - 1
        then (1 : ℝ) else 0) -
        (if Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
            (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) ≤ α n
          then (1 : ℝ) else 0)) = (D.Δ : ℝ) * z := by
    refine Finset.sum_induction _ (fun x : ℝ => ∃ z : ℤ, x = (D.Δ : ℝ) * z) ?_ ⟨0, by simp⟩ ?_
    · rintro a b ⟨za, rfl⟩ ⟨zb, rfl⟩; exact ⟨za + zb, by push_cast; ring⟩
    · intro k _
      split_ifs
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp⟩
  obtain ⟨z, hz⟩ := hz
  rw [hz, hc] at e
  push_cast at e
  have : ((sys.ℓ n ω t : ℤ) : ℝ) = ((D.Δ * c + D.Δ * z : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (sys.ℓ n ω t : ℤ) = D.Δ * (c + z) := by rw [mul_add]; exact_mod_cast this
  have : (D.Δ : ℤ) ∣ (sys.ℓ n ω t : ℤ) := ⟨c + z, h2⟩
  exact Int.natCast_dvd_natCast.mp this

end dvd

end UnknownLoads.Refined.Ev


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P4

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

/-- The clock `cᵢ(t) = ∫₀ᵗ µ i [q(s,i) − q(s,i+1)] ds`. -/
noncomputable def clk (sys : System D Ω P α) (n : ℕ) (ω : Ω) (i : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))

lemma clk_int (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T) :
    IntervalIntegrable (fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha hb)
  have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha hb)
  exact (h1.sub h2).const_mul _

lemma integrand_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s : ℝ}
    (hs : s ∈ Icc 0 D.T) :
    0 ≤ D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ∧
      D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i := by
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hQ := hsol.2.2.1 s hs
  have h1 := hQ.2.2 i
  have h2 := (hQ.2.1 i).2
  have h3 := (hQ.2.1 (i + 1)).1
  constructor
  · exact mul_nonneg hmi (by linarith)
  · calc D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hmi
      _ = D.mu * i := mul_one _

/-- `0 ≤ cᵢ(t) − cᵢ(s) ≤ µ i (t − s)` for `0 ≤ s ≤ t ≤ T`. -/
lemma clk_diff (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ D.T) :
    0 ≤ clk sys n ω i t - clk sys n ω i s ∧
      clk sys n ω i t - clk sys n ω i s ≤ D.mu * i * (t - s) := by
  unfold clk
  rw [← intervalIntegral.integral_add_adjacent_intervals (clk_int hsol i le_rfl hs (hst.trans ht))
    (clk_int hsol i hs hst ht), add_sub_cancel_left]
  constructor
  · exact intervalIntegral.integral_nonneg hst
      (fun r hr => (integrand_mem hsol i ⟨hs.trans hr.1, hr.2.trans ht⟩).1)
  · have := intervalIntegral.integral_mono_on hst (clk_int hsol i hs hst ht)
      intervalIntegrable_const
      (fun r hr => (integrand_mem hsol i ⟨hs.trans hr.1, hr.2.trans ht⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

lemma clk_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.T) : clk sys n ω i t ∈ Icc 0 (D.mu * i * D.T) := by
  have h0 : clk sys n ω i 0 = 0 := by simp [clk]
  have h1 := clk_diff hsol i le_rfl ht.1 ht.2
  have h2 := clk_diff hsol i ht.1 ht.2 le_rfl
  have h3 := clk_diff hsol i le_rfl D.T_pos.le le_rfl
  rw [h0, sub_zero] at h1 h3
  refine ⟨h1.1, ?_⟩
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  nlinarith [h2.1]

lemma Dc_eq (i : ℕ) (hi : i ≠ 0) (s : ℝ) :
    Dc sys n ω i s = (sys.N i).count ((n : ℝ) * clk sys n ω i s) ω := by
  simp [Dc, clk, hi]

/-- Right-continuity of the departure count: locally constant to the right. -/
lemma Dc_right (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ < D.T) :
    ∃ δ > 0, ∀ r ∈ Ico τ (τ + δ), r ≤ D.T → Dc sys n ω i r = Dc sys n ω i τ := by
  by_cases hi : i = 0
  · exact ⟨1, one_pos, fun r _ _ => by simp [Dc, hi]⟩
  set x0 := (n : ℝ) * clk sys n ω i τ with hx0
  have hx0nn : 0 ≤ x0 :=
    mul_nonneg n.cast_nonneg (clk_mem hsol i ⟨hτ, hτT.le⟩).1
  have hrc := (sys.N i).rightContinuous ω x0 hx0nn
  have hev : ∀ᶠ x in 𝓝[≥] x0, (sys.N i).count x ω = (sys.N i).count x0 ω := by
    have : Tendsto (fun s => (sys.N i).count s ω) (𝓝[≥] x0)
        (𝓝 ((sys.N i).count x0 ω)) := hrc
    rw [nhds_discrete, tendsto_pure] at this
    exact this
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).mp hev
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hden : 0 < (n : ℝ) * (D.mu * i) + 1 := by positivity
  refine ⟨(u - x0) / ((n : ℝ) * (D.mu * i) + 1), div_pos (sub_pos.mpr hu) hden, ?_⟩
  intro r hr hrT
  obtain ⟨h1, h2⟩ := clk_diff hsol i hτ hr.1 hrT
  have h3 : r - τ < (u - x0) / ((n : ℝ) * (D.mu * i) + 1) := by linarith [hr.2]
  rw [lt_div_iff₀ hden] at h3
  have hx : (n : ℝ) * clk sys n ω i r ∈ Ico x0 u := by
    constructor
    · rw [hx0]; exact mul_le_mul_of_nonneg_left (by linarith) n.cast_nonneg
    · have : (n : ℝ) * (clk sys n ω i r - clk sys n ω i τ) ≤ (n : ℝ) * (D.mu * i * (r - τ)) :=
        mul_le_mul_of_nonneg_left h2 n.cast_nonneg
      have h4 : (n : ℝ) * (D.mu * i * (r - τ)) ≤ ((n : ℝ) * (D.mu * i) + 1) * (r - τ) := by
        nlinarith [hr.1]
      linarith
  rw [Dc_eq i hi, Dc_eq i hi]
  exact hsub hx

/-- The departure process is càdlàg on `[0, T]`. -/
lemma dep_cadlag (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IsCadlagOn (fun t => sys.dep n ω t i) D.T := by
  constructor
  · intro τ hτ
    obtain ⟨δ, hδ, hconst⟩ := Dc_right hsol i hτ.1 hτ.2
    have hev : (fun t => sys.dep n ω t i) =ᶠ[𝓝[≥] τ] fun _ => sys.dep n ω τ i := by
      have hmem : Ico τ (min (τ + δ) D.T) ∈ 𝓝[≥] τ :=
        Ico_mem_nhdsGE (lt_min (by linarith) hτ.2)
      filter_upwards [hmem] with r hr
      rw [dep_eq, dep_eq, hconst r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        (le_trans hr.2.le (min_le_right _ _))]
    exact (continuousWithinAt_const.congr_of_eventuallyEq hev (by simp))
  · intro t ht
    obtain ⟨s0, hs0, hconst⟩ := evconst (fun s => Dc sys n ω i s) ht.1 (Dc sys n ω i D.T)
      (fun s s' hs hss' hs't => Dc_mono hsol i hs hss' (hs't.le.trans ht.2))
      (fun s hs hst => Dc_mono hsol i hs (hst.le.trans ht.2) le_rfl)
    refine ⟨(1 / (n : ℝ)) * (Dc sys n ω i s0 : ℝ), ?_⟩
    refine tendsto_const_nhds.congr' ?_
    have hmem : Ioo s0 t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hs0.2
    filter_upwards [hmem] with r hr
    rw [dep_eq, hconst r ⟨hr.1.le, hr.2⟩]

/-- The arrival process is càdlàg on `[0, T]` (it differs from `q − qₙ(0) + 𝒟` only off
`[0, T]`). -/
lemma arr_cadlag (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) :
    IsCadlagOn (fun t => sys.arr n ω t i) D.T := by
  have heq : ∀ t ∈ Icc 0 D.T, sys.arr n ω t i =
      sys.q n ω t i - sys.qInit n ω i + sys.dep n ω t i := by
    intro t ht
    have := hsol.2.2.2.1 t ht i
    simp only [System.arr, System.dep]
    linarith
  obtain ⟨hq1, hq2⟩ := hsol.1 i
  obtain ⟨hd1, hd2⟩ := dep_cadlag hsol i
  constructor
  · intro τ hτ
    have hc : ContinuousWithinAt (fun t => sys.q n ω t i - sys.qInit n ω i + sys.dep n ω t i)
        (Ici τ) τ := ((hq1 τ hτ).sub continuousWithinAt_const).add (hd1 τ hτ)
    refine hc.congr_of_eventuallyEq ?_ (heq τ ⟨hτ.1, hτ.2.le⟩)
    filter_upwards [Ico_mem_nhdsGE hτ.2] with r hr
    exact heq r ⟨hτ.1.trans hr.1, hr.2.le⟩
  · intro t ht
    obtain ⟨L1, h1⟩ := hq2 t ht
    obtain ⟨L2, h2⟩ := hd2 t ht
    refine ⟨L1 - sys.qInit n ω i + L2, ((h1.sub tendsto_const_nhds).add h2).congr' ?_⟩
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact (heq r ⟨hr.1.le, hr.2.le.trans ht.2⟩).symm

/-- Increments of the arrival process are controlled by those of `𝒩^λ_n`. -/
lemma arr_diff {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s) (ht : t ≤ D.T) (i : ℕ) :
    0 ≤ sys.arr n ω t i - sys.arr n ω s i ∧
      sys.arr n ω t i - sys.arr n ω s i ≤
        (1 / (n : ℝ)) * ((sys.arrivals n ω t : ℝ) - sys.arrivals n ω s) := by
  have hmono := N_mono sys.toPrimitives n ω hs hst ht
  simp only [System.arr, Primitives.arrivalProc]
  split_ifs with hi
  · simp only [sub_self, le_refl, true_and]
    have : (0 : ℝ) ≤ (sys.arrivals n ω t : ℝ) - sys.arrivals n ω s := by
      have : (sys.arrivals n ω s : ℝ) ≤ sys.arrivals n ω t := by exact_mod_cast hmono
      linarith
    exact mul_nonneg (by positivity) this
  · set f : ℕ → ℝ := fun j => route D.Δ (sys.U j ω)
      (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω j))
      (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω j)) i with hf
    have hsplit : ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω t), f j =
        ∑ j ∈ Finset.Icc 1 (sys.arrivals n ω s), f j +
          ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), f j := by
      have hu : Finset.Icc 1 (sys.arrivals n ω t) =
          Finset.Icc 1 (sys.arrivals n ω s) ∪ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t) := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [hu, Finset.sum_union]
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hb0 : 0 ≤ ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), f j :=
      Finset.sum_nonneg (fun j _ => route_nonneg _ _ _ _ _)
    have hb1 : ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), f j ≤
        (sys.arrivals n ω t : ℝ) - sys.arrivals n ω s := by
      calc _ ≤ ∑ j ∈ Finset.Ioc (sys.arrivals n ω s) (sys.arrivals n ω t), (1 : ℝ) :=
            Finset.sum_le_sum (fun j _ => route_le_one _ _ _ _ _)
        _ = (sys.arrivals n ω t : ℝ) - sys.arrivals n ω s := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hmono]
    rw [hsplit, mul_add, add_sub_cancel_left]
    exact ⟨mul_nonneg (by positivity) hb0, mul_le_mul_of_nonneg_left hb1 (by positivity)⟩

section errs

variable (sys : System D Ω P α) (ω : Ω)

/-- `sup_{t ∈ [0,T]} |𝒩^λ_n(t)/n − ∫₀ᵗ λ|`. -/
noncomputable def errA (n : ℕ) : ℝ :=
  sSup ((fun t => |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t|) '' Icc 0 D.T)

/-- `sup_{x ∈ [0, µ i T]} |𝒩ᵢ(nx)/n − x|`. -/
noncomputable def errD (i n : ℕ) : ℝ :=
  sSup ((fun x => |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x|) ''
    Icc 0 (D.mu * i * D.T))

lemma bddA (n : ℕ) :
    BddAbove ((fun t => |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t|) '' Icc 0 D.T) := by
  refine ⟨(1 / (n : ℝ)) * (sys.arrivals n ω D.T : ℝ) + D.cumRate D.T, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 : (sys.arrivals n ω t : ℝ) ≤ sys.arrivals n ω D.T := by
    exact_mod_cast N_mono sys.toPrimitives n ω ht.1 ht.2 le_rfl
  have h2 := cumRate_nonneg D ht.1 ht.2
  have h3 := cumRate_mono D ht.1 ht.2 le_rfl
  have h4 : 0 ≤ (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) := by positivity
  have h5 : (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) ≤ (1 / (n : ℝ)) * (sys.arrivals n ω D.T : ℝ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [abs_le]; constructor <;> linarith

lemma bddD (i n : ℕ) :
    BddAbove ((fun x => |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x|) ''
      Icc 0 (D.mu * i * D.T)) := by
  refine ⟨(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * (D.mu * i * D.T)) ω : ℝ) + D.mu * i * D.T, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ((sys.N i).count ((n : ℝ) * x) ω : ℝ) ≤ (sys.N i).count ((n : ℝ) * (D.mu * i * D.T)) ω := by
    exact_mod_cast (sys.N i).mono ω (mul_nonneg n.cast_nonneg hx.1)
      (mul_le_mul_of_nonneg_left hx.2 n.cast_nonneg)
  have h4 : 0 ≤ (1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

lemma le_errA (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ errA sys ω n :=
  le_csSup (bddA sys ω n) (mem_image_of_mem _ ht)

lemma le_errD (i n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (D.mu * i * D.T)) :
    |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x| ≤ errD sys ω i n :=
  le_csSup (bddD sys ω i n) (mem_image_of_mem _ hx)

lemma errA_nonneg (n : ℕ) : 0 ≤ errA sys ω n :=
  (abs_nonneg _).trans (le_errA sys ω n ⟨le_rfl, D.T_pos.le⟩)

lemma errD_nonneg (i n : ℕ) : 0 ≤ errD sys ω i n := by
  have hmi : 0 ≤ D.mu * (i : ℝ) * D.T :=
    mul_nonneg (mul_nonneg D.mu_pos.le i.cast_nonneg) D.T_pos.le
  exact (abs_nonneg _).trans (le_errD sys ω i n ⟨le_rfl, hmi⟩)

lemma errA_tendsto
    (h30b : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ ε) :
    Tendsto (errA sys ω) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h30b (ε / 2) (by positivity))
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (errA_nonneg sys ω n)]
  have : errA sys ω n ≤ ε / 2 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (⟨le_rfl, D.T_pos.le⟩ : (0 : ℝ) ∈ Icc 0 D.T)⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hN0 n hn t ht
  linarith

lemma errD_tendsto (i : ℕ) (hi : 1 ≤ i)
    (h30c : ∀ i : ℕ, 1 ≤ i → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T), |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε) :
    Tendsto (errD sys ω i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h30c i hi (ε / 2) (by positivity))
  refine ⟨N0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (errD_nonneg sys ω i n)]
  have hmi : 0 ≤ D.mu * (i : ℝ) * D.T :=
    mul_nonneg (mul_nonneg D.mu_pos.le i.cast_nonneg) D.T_pos.le
  have : errD sys ω i n ≤ ε / 2 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (⟨le_rfl, hmi⟩ : (0 : ℝ) ∈ Icc 0 (D.mu * i * D.T))⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hN0 n hn t ht
  linarith

end errs

lemma arr_lip (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |sys.arr n ω t i - sys.arr n ω s i| ≤ max D.C 0 * |t - s| + 2 * errA sys ω n := by
  have key : ∀ a b : ℝ, a ∈ Icc 0 D.T → b ∈ Icc 0 D.T → a ≤ b →
      |sys.arr n ω b i - sys.arr n ω a i| ≤ max D.C 0 * |b - a| + 2 * errA sys ω n := by
    intro a b ha hb hab
    obtain ⟨h1, h2⟩ := arr_diff (sys := sys) (n := n) (ω := ω) hab ha.1 hb.2 i
    have e1 := (abs_le.1 (le_errA sys ω n ha))
    have e2 := (abs_le.1 (le_errA sys ω n hb))
    have hc := cumRate_lip D ha.1 hab hb.2
    have hC : D.C * (b - a) ≤ max D.C 0 * |b - a| := by
      rw [abs_of_nonneg (by linarith)]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    rw [abs_of_nonneg h1]
    have : (1 / (n : ℝ)) * ((sys.arrivals n ω b : ℝ) - sys.arrivals n ω a) =
        ((1 / (n : ℝ)) * (sys.arrivals n ω b : ℝ) - D.cumRate b) -
          ((1 / (n : ℝ)) * (sys.arrivals n ω a : ℝ) - D.cumRate a) +
            (D.cumRate b - D.cumRate a) := by ring
    linarith [e1.1, e2.2]
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · rw [abs_sub_comm, abs_sub_comm t s]; exact key t s ht hs h

lemma dep_lip (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) (hi : i ≠ 0)
    {s t : ℝ} (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |sys.dep n ω t i - sys.dep n ω s i| ≤ D.mu * i * |t - s| + 2 * errD sys ω i n := by
  have key : ∀ a b : ℝ, a ∈ Icc 0 D.T → b ∈ Icc 0 D.T → a ≤ b →
      |sys.dep n ω b i - sys.dep n ω a i| ≤ D.mu * i * |b - a| + 2 * errD sys ω i n := by
    intro a b ha hb hab
    rw [dep_eq, dep_eq, Dc_eq i hi, Dc_eq i hi]
    have e1 := abs_le.1 (le_errD sys ω i n (clk_mem hsol i ha))
    have e2 := abs_le.1 (le_errD sys ω i n (clk_mem hsol i hb))
    obtain ⟨c1, c2⟩ := clk_diff hsol i ha.1 hab hb.2
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  rcases le_total s t with h | h
  · exact key s t hs ht h
  · rw [abs_sub_comm, abs_sub_comm t s]; exact key t s ht hs h

lemma arr_zero_t (i : ℕ) : sys.arr n ω 0 i = 0 := by
  simp [System.arr, Primitives.arrivalProc, Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]

lemma dep_zero_t (i : ℕ) : sys.dep n ω 0 i = 0 := by
  simp [System.dep, Primitives.departureProc, (sys.N i).zero]

theorem lemma22 (ω : Ω)
    (hsol : ∀ n : ℕ, 1 ≤ n → sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (h30b : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ ε)
    (h30c : ∀ i : ℕ, 1 ≤ i → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T), |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε) :
    ∀ i : ℕ, ∃ M > (0 : ℝ), ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        LipSet D.T M (ε n) (fun t => sys.arr n ω t i) ∧
        LipSet D.T M (ε n) (fun t => sys.dep n ω t i) := by
  intro i
  have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hi : i = 0
  · subst hi
    refine ⟨1, one_pos, fun n => 1 / ((n : ℝ) + 1), fun n => by positivity, hinv, ?_⟩
    intro n hn
    have ha0 : ∀ t, sys.arr n ω t 0 = 0 := fun t => by simp [System.arr, Primitives.arrivalProc]
    have hd0 : ∀ t, sys.dep n ω t 0 = 0 := fun t => by simp [System.dep, Primitives.departureProc]
    have hz : ∀ (x : ℝ → ℝ), (∀ t, x t = 0) → LipSet D.T 1 (1 / ((n : ℝ) + 1)) x := by
      intro x hx
      have hxe : x = fun _ => 0 := funext hx
      subst hxe
      refine ⟨⟨fun t _ => continuousWithinAt_const, fun t _ => ⟨0, tendsto_const_nhds⟩⟩, rfl, ?_⟩
      intro s _ t _
      simp only [sub_self, abs_zero]
      positivity
    exact ⟨hz _ ha0, hz _ hd0⟩
  have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi
  set M : ℝ := max D.C 0 + D.mu * i + 1 with hM
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  refine ⟨M, by positivity, fun n => 2 * errA sys ω n + 2 * errD sys ω i n + 1 / ((n : ℝ) + 1),
    fun n => by have := errA_nonneg sys ω n; have := errD_nonneg sys ω i n; positivity, ?_, ?_⟩
  · have h1 := errA_tendsto sys ω h30b
    have h2 := errD_tendsto sys ω i hi1 h30c
    simpa using ((h1.const_mul 2).add (h2.const_mul 2)).add hinv
  · intro n hn
    have hA := errA_nonneg sys ω n
    have hD := errD_nonneg sys ω i n
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨⟨arr_cadlag (hsol n hn) i, arr_zero_t i, fun s hs t ht => ?_⟩,
      ⟨dep_cadlag (hsol n hn) i, dep_zero_t i, fun s hs t ht => ?_⟩⟩
    · have := arr_lip (hsol n hn) i hs ht
      have : max D.C 0 * |t - s| ≤ M * |t - s| :=
        mul_le_mul_of_nonneg_right (by rw [hM]; linarith) (abs_nonneg _)
      linarith
    · have := dep_lip (hsol n hn) i hi hs ht
      have : D.mu * i * |t - s| ≤ M * |t - s| :=
        mul_le_mul_of_nonneg_right (by rw [hM]; linarith [le_max_right D.C 0]) (abs_nonneg _)
      linarith

end UnknownLoads.Refined.P4


open UnknownLoads.Refined in
theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (ω : Ω) (hinit : sys.InitAt ω)
    (hsol : ∀ n : ℕ, 1 ≤ n → sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (h30a : ∀ i, Tendsto (fun n => sys.q n ω 0 i) atTop (𝓝 (sys.q0 i)))
    (h30b : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 D.T,
      |(1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - D.cumRate t| ≤ ε)
    (h30c : ∀ i : ℕ, 1 ≤ i → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Icc 0 (D.mu * i * D.T), |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * t) ω : ℝ) - t| ≤ ε) :
    ∀ i : ℕ, ∃ M > (0 : ℝ), ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        LipSet D.T M (ε n) (fun t => sys.arr n ω t i) ∧
        LipSet D.T M (ε n) (fun t => sys.dep n ω t i) :=
  UnknownLoads.Refined.P4.lemma22 (sys := sys) ω hsol h30b h30c
