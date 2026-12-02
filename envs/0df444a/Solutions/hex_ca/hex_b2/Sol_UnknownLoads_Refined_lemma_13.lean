-- Prove2me | solution 1 for UnknownLoads.Refined.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:52:25.443475+00:00
-- url     : https://prove2.me/submissions/f9330e38-9029-47f6-abb9-4a515f89428c

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction
import Definitions.hex_58.hex_9f.Def_UnknownLoads_Refined_System
import Theorems.hex_36.hex_77.Thm_UnknownLoads_Refined_cadlag_integrableOn
import Theorems.hex_5c.hex_7d.Thm_UnknownLoads_Refined_proposition_8
import Theorems.hex_f0.hex_3e.Thm_UnknownLoads_Refined_route_sum_eq_one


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

namespace UnknownLoads.Refined.P9

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma arr_zero : sys.arrivals n ω 0 = 0 := by
  simp [Primitives.arrivals, LoadData.cumRate, (sys.N 0).zero]

/-- The `k`-th arrival epoch `τ_{n,k}`: it lies in `(0, t]` when `k ≤ 𝒩(t)`, the arrival count
there equals `k`, and it is smaller before. -/
lemma jt_props (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : t ∈ Icc 0 D.T)
    (hkt : k ≤ sys.arrivals n ω t) :
    sys.jumpTime n ω k ∈ Ioc 0 t ∧ sys.arrivals n ω (sys.jumpTime n ω k) = k ∧
      ∀ s ∈ Ico 0 (sys.jumpTime n ω k), sys.arrivals n ω s < k := by
  set S := {r : ℝ | 0 ≤ r ∧ k ≤ sys.arrivals n ω r} with hS
  have htS : t ∈ S := ⟨ht.1, hkt⟩
  have hbdd : BddBelow S := ⟨0, fun r hr => hr.1⟩
  have hτdef : sys.jumpTime n ω k = sInf S := by
    unfold Primitives.jumpTime; rw [if_neg (by omega)]
  set τ := sys.jumpTime n ω k with hτ
  have hτt : τ ≤ t := hτdef ▸ csInf_le hbdd htS
  have hτ0 : 0 ≤ τ := hτdef ▸ le_csInf ⟨t, htS⟩ (fun r hr => hr.1)
  have hNτ : k ≤ sys.arrivals n ω τ := by
    rcases lt_or_eq_of_le (hτt.trans ht.2) with hτT | hτT
    · obtain ⟨δ, hδ, hδr⟩ := N_right sys.toPrimitives n ω hτ0 hτT
      have hδ' : sInf S < τ + min δ (D.T - τ) := by
        have := lt_min hδ (sub_pos.mpr hτT); rw [← hτdef]; linarith
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt ⟨t, htS⟩ hδ'
      have hrτ : τ ≤ r := hτdef ▸ csInf_le hbdd hrS
      have hr1 : r < τ + δ := lt_of_lt_of_le hr (by linarith [min_le_left δ (D.T - τ)])
      have hrt : r ≤ D.T := by linarith [min_le_right δ (D.T - τ)]
      rw [← hδr r ⟨hrτ, hr1⟩ hrt]
      exact hrS.2
    · have : τ = t := le_antisymm hτt (hτT ▸ ht.2)
      rw [this]; exact hkt
  have hbelow : ∀ r ∈ Ico 0 τ, sys.arrivals n ω r < k := by
    intro r hr
    by_contra h
    push Not at h
    have := hτdef ▸ csInf_le hbdd ⟨hr.1, h⟩
    linarith [hr.2]
  have hτpos : 0 < τ := by
    rcases lt_or_eq_of_le hτ0 with h | h
    · exact h
    · rw [← h, arr_zero] at hNτ; omega
  have harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ :=
    fun s hs => (hbelow s hs).trans_le hNτ
  obtain ⟨-, -, ⟨s0, hs0, h0⟩, -⟩ :=
    arrival_jump hn hsol hsimp ⟨hτpos, hτt.trans ht.2⟩ harr
  have e := h0 s0 ⟨le_rfl, hs0.2⟩
  have := hbelow s0 hs0
  exact ⟨⟨hτpos, hτt⟩, by omega, hbelow⟩

/-- `Δ ∣ a`, `Δ ∣ b`, `a < b` give `a + Δ ≤ b`. -/
lemma dvd_add_le {Δ a b : ℕ} (ha : Δ ∣ a) (hb : Δ ∣ b) (hab : a < b) : a + Δ ≤ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have hxy : x < y := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left Δ h; omega
  have := Nat.mul_le_mul_left Δ (show x + 1 ≤ y by omega)
  rw [mul_add, mul_one] at this; exact this

/-- If `ℓ ≤ j` (both multiples of `Δ`), `q(j) < 1` and `q(ℓ + Δ) < 1`, no arrival is routed to
a column `i > j`. -/
lemma route_zero_above (Δ : ℕ) (u : ℝ) (q : ℕ → ℝ) {ℓ j i : ℕ} (hℓj : ℓ ≤ j) (hdl : Δ ∣ ℓ)
    (hdj : Δ ∣ j) (hqj : q j < 1) (hh : q (ℓ + Δ) ≠ 1) (hi : j < i) : route Δ u q ℓ i = 0 := by
  unfold route
  rw [if_neg (by omega)]
  by_cases hb : i - 1 < ℓ + Δ
  · rw [if_pos hb]
    have hlj : ℓ = j := by
      by_contra hne
      have := dvd_add_le hdl hdj (lt_of_le_of_ne hℓj hne)
      omega
    subst hlj
    rw [if_neg (fun h => by linarith [h.1])]
  · rw [if_neg hb, if_neg (fun h => hh h.1)]

/-- At an arrival epoch where all pools have at least `hₙ` tasks right before the arrival, the
threshold increases by `Δ`. -/
lemma incr_of_mis (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα1 : α n < 1) {t : ℝ} (ht : t ∈ Ioc 0 D.T)
    (harr : ∀ s ∈ Ico 0 t, sys.arrivals n ω s < sys.arrivals n ω t)
    (hmis : Primitives.qLeft (sys.q n ω) t (Function.leftLim (sys.ℓ n ω) t + D.Δ) = 1) :
    sys.ℓ n ω t = Function.leftLim (sys.ℓ n ω) t + D.Δ := by
  obtain ⟨-, -, -, -, hℓ⟩ := arrival_jump hn hsol hsimp ht harr
  have hQ := qLeft_mem hsol ht
  set Q' := Primitives.qLeft (sys.q n ω) t with hQ'
  set l' := Function.leftLim (sys.ℓ n ω) t with hl'
  have h1 : Q' l' = 1 := by
    have a := antitone_nat_of_succ_le hQ.2.2 (show l' ≤ l' + D.Δ by omega)
    have b := (hQ.2.1 l').2
    rw [hmis] at a; linarith
  have hinc : Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1 := ⟨h1, by rw [hmis]; linarith⟩
  have hndec : ¬ Q' l' ≤ α n := by rw [h1]; linarith
  rw [if_pos hinc, if_neg hndec] at hℓ
  have : (sys.ℓ n ω t : ℝ) = ((l' + D.Δ : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- If the invariant of Remark 2 fails right before the `k`-th arrival, then it failed before
every earlier arrival, each of which raised the threshold: `ℓₙ(τ_{n,k}) ≥ kΔ`. -/
lemma mis_ell (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) :
    ∀ k : ℕ, 1 ≤ k → k ≤ sys.arrivals n ω D.T →
      Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k)
        (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k) + D.Δ) = 1 →
      k * D.Δ ≤ sys.ℓ n ω (sys.jumpTime n ω k) := by
  have hTT : D.T ∈ Icc 0 D.T := ⟨D.T_pos.le, le_rfl⟩
  have hα1 : α n < 1 := by
    have : 0 < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    linarith
  have harr_of : ∀ k, 1 ≤ k → k ≤ sys.arrivals n ω D.T →
      ∀ s ∈ Ico 0 (sys.jumpTime n ω k),
        sys.arrivals n ω s < sys.arrivals n ω (sys.jumpTime n ω k) := by
    intro k hk hkT s hs
    obtain ⟨-, h2, h3⟩ := jt_props hn hsol hsimp hk hTT hkT
    rw [h2]; exact h3 s hs
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hkT hmis
    obtain ⟨h1, -, -⟩ := jt_props hn hsol hsimp le_rfl hTT hkT
    rw [incr_of_mis hn hsol hsimp hα1 ⟨h1.1, h1.2⟩ (harr_of 1 le_rfl hkT) hmis]
    omega
  | succ k hk ih =>
    intro hkT hmis
    have hkT' : k ≤ sys.arrivals n ω D.T := by omega
    obtain ⟨a1, a2, a3⟩ := jt_props hn hsol hsimp hk hTT hkT'
    obtain ⟨b1, b2, b3⟩ := jt_props hn hsol hsimp (by omega : 1 ≤ k + 1) hTT hkT
    set τ' := sys.jumpTime n ω k with hτ'
    set τ := sys.jumpTime n ω (k + 1) with hτ
    have hlt : τ' < τ := by
      by_contra h; push Not at h
      rcases lt_or_eq_of_le h with h | h
      · have := a3 τ ⟨b1.1.le, h⟩; omega
      · rw [h] at b2; omega
    -- between `τ'` and `τ` there is no arrival
    have hflat : ∀ s ∈ Ico τ' τ, sys.arrivals n ω s = sys.arrivals n ω τ' := by
      intro s hs
      have c1 := N_mono sys.toPrimitives n ω a1.1.le hs.1 (hs.2.le.trans b1.2)
      have c2 := b3 s ⟨a1.1.le.trans hs.1, hs.2⟩
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨b1.1, b1.2⟩
    obtain ⟨s0, hs0, hc⟩ := left_const hsol hτI (Function.leftLim (sys.ℓ n ω) τ + D.Δ)
    set s := max s0 τ' with hs
    have hsI : s ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hlt⟩
    have hsI' : s ∈ Ico τ' τ := ⟨le_max_right _ _, max_lt hs0.2 hlt⟩
    obtain ⟨-, -, hqs, hℓs, -⟩ := hc s hsI
    have hsT : s ∈ Icc 0 D.T := ⟨a1.1.le.trans hsI'.1, hsI'.2.le.trans b1.2⟩
    have hτ'T : τ' ∈ Icc 0 D.T := ⟨a1.1.le, a1.2⟩
    -- the invariant also failed before the `k`-th arrival
    have hmis' : Primitives.qLeft (sys.q n ω) τ'
        (Function.leftLim (sys.ℓ n ω) τ' + D.Δ) = 1 := by
      by_contra hne
      have hQ := qLeft_mem hsol (t := τ') ⟨a1.1, a1.2⟩
      have hlt1 := lt_of_le_of_ne ((hQ.2.1 _).2) hne
      have hstep := r2_step hn hsol hsimp hα hinit ⟨a1.1, a1.2⟩ (harr_of k hk hkT') hlt1
      have hr := r2 hn hsol hsimp hα hinit 0 a1.1.le hsI'.1 hsT.2
        (by rw [hflat s hsI']; omega) hstep
      rw [hℓs, hqs, hmis] at hr
      exact lt_irrefl _ hr
    have ih' := ih hkT' hmis'
    have hℓeq : Function.leftLim (sys.ℓ n ω) τ = sys.ℓ n ω τ' := by
      rw [← hℓs]; exact ell_congr hsol hsT hτ'T (hflat s hsI')
    rw [incr_of_mis hn hsol hsimp hα1 hτI (harr_of (k + 1) (by omega) hkT) hmis, hℓeq]
    rw [add_mul, one_mul]; omega

/-- On an interval where `ℓₙ ≤ j` and `qₙ(j) < 1` (with `j ∈ Δℕ`), the columns `i > j` receive at
most `j/n` arrivals (scaled), all of them before Remark 2's invariant sets in. -/
lemma arr_tail (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) (hdvd : D.Δ ∣ sys.ℓInit n ω)
    {j : ℕ} (hdj : D.Δ ∣ j) {t0 t1 : ℝ} (ht0 : 0 ≤ t0) (_h01 : t0 ≤ t1) (ht1 : t1 ≤ D.T)
    (hb : ∀ t ∈ Icc t0 t1, sys.ℓ n ω t ≤ j ∧ sys.q n ω t j < 1) {t : ℝ} (ht : t ∈ Icc t0 t1)
    {i : ℕ} (hi : j < i) :
    0 ≤ sys.arr n ω t i - sys.arr n ω t0 i ∧
      sys.arr n ω t i - sys.arr n ω t0 i ≤ (j : ℝ) / n := by
  have hi0 : i ≠ 0 := by omega
  have htT : t ∈ Icc 0 D.T := ⟨ht0.trans ht.1, ht.2.trans ht1⟩
  set m := sys.arrivals n ω t0 with hm
  set M := sys.arrivals n ω t with hM
  have hmM : m ≤ M := N_mono sys.toPrimitives n ω ht0 ht.1 htT.2
  have hMT : M ≤ sys.arrivals n ω D.T := N_mono sys.toPrimitives n ω htT.1 htT.2 le_rfl
  set r : ℕ → ℝ := fun k => route D.Δ (sys.U k ω)
    (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) i with hr
  have hsplit : sys.arr n ω t i - sys.arr n ω t0 i =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k := by
    unfold System.arr Primitives.arrivalProc
    simp only [hi0, if_false]
    have hI : ∀ a b : ℕ, Finset.Icc (a + 1) b = Finset.Ioc a b := fun a b => by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hm, ← hM, show (1 : ℕ) = 0 + 1 from rfl, hI, hI]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmM]
    simp only [hr]
    ring
  have hsupp : ∀ k ∈ Finset.Ioc m M, r k ≠ 0 → k ≤ j := by
    intro k hk hrk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    obtain ⟨c1, c2, c3⟩ := jt_props hn hsol hsimp hk1 htT hk.2
    set τ := sys.jumpTime n ω k with hτ
    have hτ0 : t0 < τ := by
      by_contra h; push Not at h
      have := N_mono sys.toPrimitives n ω c1.1.le h (ht.1.trans htT.2) |>.trans_eq hm.symm
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨c1.1, c1.2.trans htT.2⟩
    obtain ⟨s0, hs0, hc⟩ := left_const hsol hτI j
    set s := max s0 t0 with hs
    have hsI : s ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ0⟩
    obtain ⟨-, -, hqs, hℓs, -⟩ := hc s hsI
    have hst : s ∈ Icc t0 t1 := ⟨le_max_right _ _, (hsI.2.le.trans c1.2).trans ht.2⟩
    have hsT : s ∈ Icc 0 D.T := ⟨ht0.trans hst.1, hst.2.trans ht1⟩
    obtain ⟨hbl, hbq⟩ := hb s hst
    have hdl := ell_dvd hsol hdvd hsT
    rw [hℓs] at hbl hdl
    rw [hqs] at hbq
    by_cases hmis : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) = 1
    · have h1 : k * D.Δ ≤ sys.ℓ n ω τ := mis_ell hn hsol hsimp hα hinit k hk1 (hk.2.trans hMT) hmis
      have h2 := (hb τ ⟨hτ0.le, c1.2.trans ht.2⟩).1
      have h3 : k ≤ k * D.Δ := Nat.le_mul_of_pos_right k D.one_le_Δ
      omega
    · exact absurd (route_zero_above D.Δ (sys.U k ω) _ hbl hdl hdj hbq hmis hi) hrk
  have hsum : ∑ k ∈ Finset.Ioc m M, r k ≤ j := by
    calc ∑ k ∈ Finset.Ioc m M, r k ≤ ∑ k ∈ Finset.Ioc m M, (if k ≤ j then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro k hk
          by_cases hkj : k ≤ j
          · rw [if_pos hkj]; exact route_le_one _ _ _ _ _
          · rw [if_neg hkj]
            by_contra h; push Not at h
            exact hkj (hsupp k hk (ne_of_gt (lt_of_le_of_ne (route_nonneg _ _ _ _ _)
              (Ne.symm (by intro h'; rw [h'] at h; exact lt_irrefl _ h)))))
      _ = ((Finset.Ioc m M).filter (fun k => k ≤ j)).card := by
          rw [Finset.sum_boole]
      _ ≤ (Finset.Icc 1 j).card := by
          exact_mod_cast Finset.card_le_card (fun k hk => by
            rw [Finset.mem_filter, Finset.mem_Ioc] at hk
            rw [Finset.mem_Icc]; omega)
      _ = j := by simp
  have hnn : 0 ≤ ∑ k ∈ Finset.Ioc m M, r k :=
    Finset.sum_nonneg (fun k _ => route_nonneg _ _ _ _ _)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [hsplit]
  refine ⟨by positivity, ?_⟩
  calc (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k ≤ (1 / (n : ℝ)) * j :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (j : ℝ) / n := by ring

/-- The departure clock `∫₀ᵗ µ i [q(s, i) − q(s, i+1)] ds` lies in `[0, µ i T]`. -/
lemma clock_mem (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) (i : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.T) :
    (∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))) ∈
      Icc 0 (D.mu * i * D.T) := by
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  have hb : ∀ s ∈ Icc 0 D.T, 0 ≤ D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ∧
      D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i := by
    intro s hs
    have hQ := hsol.2.2.1 s hs
    have h1 := hQ.2.2 i
    have h2 := (hQ.2.1 i).2
    have h3 := (hQ.2.1 (i + 1)).1
    constructor
    · exact mul_nonneg hmi (by linarith)
    · calc D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) ≤ D.mu * i * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hmi
        _ = D.mu * i := mul_one _
  constructor
  · exact intervalIntegral.integral_nonneg ht.1 (fun s hs => (hb s ⟨hs.1, hs.2.trans ht.2⟩).1)
  · have hint : IntervalIntegrable (fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)))
        volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
      have h1 := (q_int hsol i).mono_set (Icc_subset_Icc le_rfl ht.2)
      have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc le_rfl ht.2)
      exact (h1.sub h2).const_mul _
    have := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
      (fun s hs => (hb s ⟨hs.1, hs.2.trans ht.2⟩).2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    calc _ ≤ t * (D.mu * i) := this
      _ ≤ D.T * (D.mu * i) := mul_le_mul_of_nonneg_right ht.2 hmi
      _ = D.mu * i * D.T := by ring

/-- Abel summation: `∑_{i<N} (a+i)(zᵢ − zᵢ₊₁) = ∑_{i<N} zᵢ + (a−1) z₀ − (a+N−1) z_N`. -/
lemma abel_id (z : ℕ → ℝ) (a : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (a + i) * (z i - z (i + 1)) =
      ∑ i ∈ Finset.range N, z i + (a - 1) * z 0 - (a + N - 1) * z N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    push_cast; ring

/-- (12c)-type control of the departures: `|𝒟ₙ(t, i) − ∫₀ᵗ µ i [qₙ(s,i) − qₙ(s,i+1)] ds| ≤ ε`. -/
lemma dep_close (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω)) {i : ℕ} (hi : 1 ≤ i)
    {ε : ℝ} (h : ∀ x ∈ Icc 0 (D.mu * i * D.T),
      (n : ℝ) ^ (0 : ℝ) * |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x| ≤ ε)
    {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    |sys.dep n ω t i - ∫ s in (0 : ℝ)..t, D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1))| ≤ ε := by
  have := h _ (clock_mem hsol i ht)
  rw [Real.rpow_zero, one_mul] at this
  unfold System.dep Primitives.departureProc
  rw [if_neg (by omega)]
  exact this

end UnknownLoads.Refined.P9

namespace UnknownLoads.Refined.P9

open UnknownLoads.Refined UnknownLoads.Refined.Ev

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

/-- The limit equation `y(t,i) = y(t₀,i) − ∫_{t₀}^t µ i [y(s,i) − y(s,i+1)] ds` for `i > j`. -/
lemma inteq (sys : System D Ω P α) (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (hα : ∀ k, α (φ k) < 1 - 1 / (φ k : ℝ)) (y : ℝ → ℕ → ℝ)
    (ha : ∀ i, TendstoUniformlyOn (fun k t => sys.q (φ k) ω t i) (fun t => y t i) atTop
      (Icc 0 D.T))
    (hcont : ∀ i, ContinuousOn (fun t => y t i) (Icc 0 D.T))
    (j : ℕ) (hdj : D.Δ ∣ j) (t₀ t₁ : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ D.T)
    (hb : ∀ t ∈ Icc t₀ t₁, ∀ k, sys.ℓ (φ k) ω t ≤ j ∧ sys.q (φ k) ω t j < 1)
    (i : ℕ) (hi : j < i) (t : ℝ) (ht : t ∈ Icc t₀ t₁) :
    y t i = y t₀ i - ∫ s in t₀..t, D.mu * i * (y s i - y s (i + 1)) := by
  obtain ⟨hinitω, hss, -, -, -, -, -, -, h12c⟩ := hω
  have hφ1 : ∀ k, 1 ≤ φ k := fun k => hφ₀.trans (hφ.monotone (Nat.zero_le k))
  have hi1 : 1 ≤ i := by omega
  have htT : t ∈ Icc 0 D.T := ⟨ht₀.trans ht.1, ht.2.trans ht₁⟩
  have ht0T : t₀ ∈ Icc 0 D.T := ⟨ht₀, ht₀₁.le.trans ht₁⟩
  have hsub : uIcc t₀ t ⊆ Icc 0 D.T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc ht₀ htT.2
  set g : ℝ → ℝ := fun s => D.mu * i * (y s i - y s (i + 1)) with hg
  have hgc : ContinuousOn g (Icc 0 D.T) :=
    continuousOn_const.mul ((hcont i).sub (hcont (i + 1)))
  have hgint : IntervalIntegrable g volume t₀ t := (hgc.mono hsub).intervalIntegrable
  set X := y t i - y t₀ i + ∫ s in t₀..t, g s with hX
  suffices hXle : ∀ ε > 0, |X| ≤ 6 * ε by
    have : X = 0 := by
      by_contra hne
      have hpos : 0 < |X| := abs_pos.mpr hne
      have := hXle (|X| / 12) (by positivity)
      linarith
    simp only [hX] at this
    linarith
  intro ε hε
  have hmi : 0 ≤ D.mu * (i : ℝ) := mul_nonneg D.mu_pos.le i.cast_nonneg
  set η := ε / (2 * (D.mu * i) * D.T + 1) with hη
  have hden : 0 < 2 * (D.mu * i) * D.T + 1 := by
    have := D.T_pos; positivity
  have hηpos : 0 < η := div_pos hε hden
  have hηε : η ≤ ε := div_le_self hε.le (by have := D.T_pos; nlinarith)
  have hηT : 2 * (D.mu * i) * η * D.T ≤ ε := by
    have e : η * (2 * (D.mu * i) * D.T + 1) = ε := div_mul_cancel₀ ε hden.ne'
    nlinarith
  have F1 := Metric.tendstoUniformlyOn_iff.mp (ha i) η hηpos
  have F2 := Metric.tendstoUniformlyOn_iff.mp (ha (i + 1)) η hηpos
  have F3 := hφ.tendsto_atTop.eventually (h12c 0 ⟨le_rfl, by norm_num⟩ i hi1 ε hε)
  have F4 : ∀ᶠ k in atTop, (j : ℝ) / (φ k : ℝ) < ε := by
    have h : Tendsto (fun n : ℕ => (j : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)
    exact hφ.tendsto_atTop.eventually ((tendsto_order.1 h).2 ε hε)
  obtain ⟨k, f1, f2, f3, f4⟩ := (F1.and (F2.and (F3.and F4))).exists
  set n := φ k with hn
  obtain ⟨hsol, hsimp⟩ := hss n (hφ1 k)
  obtain ⟨-, hinit, hdvd, -, -⟩ := hinitω n (hφ1 k)
  -- arrivals
  obtain ⟨hA1, hA2⟩ := arr_tail (hφ1 k) hsol hsimp (hα k) hinit hdvd hdj ht₀ ht₀₁.le ht₁
    (fun s hs => hb s hs k) ht hi
  -- departures
  have hD1 := dep_close hsol hi1 f3 htT
  have hD0 := dep_close hsol hi1 f3 ht0T
  set gn : ℝ → ℝ := fun s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) with hgn
  have hgnint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ D.T → IntervalIntegrable gn volume a b := by
    intro a b ha' hab hb'
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha' hb')
    have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha' hb')
    exact (h1.sub h2).const_mul _
  have hsplit : (∫ s in (0 : ℝ)..t, gn s) - ∫ s in (0 : ℝ)..t₀, gn s = ∫ s in t₀..t, gn s :=
    intervalIntegral.integral_interval_sub_left (hgnint 0 t le_rfl htT.1 htT.2)
      (hgnint 0 t₀ le_rfl ht₀ ht0T.2)
  -- integrals
  have hI : |(∫ s in t₀..t, gn s) - ∫ s in t₀..t, g s| ≤ ε := by
    rw [← intervalIntegral.integral_sub (hgnint t₀ t ht₀ ht.1 htT.2) hgint]
    have hbound : ∀ s ∈ Ι t₀ t, ‖gn s - g s‖ ≤ 2 * (D.mu * i) * η := by
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      have hsT : s ∈ Icc 0 D.T := ⟨ht₀.trans hs.1.le, hs.2.trans htT.2⟩
      have e1 := f1 s hsT
      have e2 := f2 s hsT
      rw [Real.dist_eq] at e1 e2
      simp only [hgn, hg, Real.norm_eq_abs]
      rw [show D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) - D.mu * i * (y s i - y s (i + 1))
        = (D.mu * i) * ((sys.q n ω s i - y s i) - (sys.q n ω s (i + 1) - y s (i + 1))) by ring,
        abs_mul, abs_of_nonneg hmi]
      have : |(sys.q n ω s i - y s i) - (sys.q n ω s (i + 1) - y s (i + 1))| ≤ 2 * η := by
        rw [abs_sub_comm] at e1 e2
        have := abs_sub (sys.q n ω s i - y s i) (sys.q n ω s (i + 1) - y s (i + 1))
        linarith
      nlinarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at this
    have h3 : 2 * (D.mu * i) * η * (t - t₀) ≤ 2 * (D.mu * i) * η * D.T := by
      apply mul_le_mul_of_nonneg_left (by linarith [htT.2]) (by positivity)
    linarith
  -- the equations of the `n`-th system
  have eqt := hsol.2.2.2.1 t htT i
  have eq0 := hsol.2.2.2.1 t₀ ht0T i
  have e1 := f1 t htT
  have e0 := f1 t₀ ht0T
  rw [Real.dist_eq] at e1 e0
  unfold System.arr at hA1 hA2
  unfold System.dep at hD1 hD0
  simp only [hgn] at hsplit hI
  rw [abs_le] at hD1 hD0 hI
  rw [abs_lt] at e1 e0
  rw [abs_le]
  constructor <;> simp only [hX] <;> nlinarith

lemma tuo_sum (G : ℕ → ℕ → ℝ → ℝ) (g : ℕ → ℝ → ℝ) (S : Set ℝ)
    (h : ∀ i, TendstoUniformlyOn (fun k t => G i k t) (g i) atTop S) (s : Finset ℕ) :
    TendstoUniformlyOn (fun k t => ∑ i ∈ s, G i k t) (fun t => ∑ i ∈ s, g i t) atTop S := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => Eventually.of_forall
      (fun _ _ _ => by simpa using hε))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem prop9a (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (hα : ∀ k, α (φ k) < 1 - 1 / (φ k : ℝ))
    (y : ℝ → ℕ → ℝ)
    (ha : ∀ i, TendstoUniformlyOn (fun k t => sys.q (φ k) ω t i) (fun t => y t i) atTop
      (Icc 0 D.T))
    (j : ℕ) (hj : ∃ i : ℕ, 1 ≤ i ∧ j = i * D.Δ) (t₀ t₁ : ℝ)
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ ≤ D.T)
    (hb : ∀ t ∈ Icc t₀ t₁, ∀ k, sys.ℓ (φ k) ω t ≤ j ∧ sys.q (φ k) ω t j < 1)
    (hu : 0 < D.fluidU sys.q0 t₀) :
    (∀ i, j < i → ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s => y s i) (-(D.mu * i) * (y t i - y t (i + 1))) t) ∧
    ∃ v : ℝ → ℝ,
      TendstoUniformlyOn (fun k t => sys.tailMass (φ k) ω t (j + 1)) v atTop (Icc 0 D.T) ∧
      ∀ t ∈ Icc t₀ t₁, v t < D.fluidU sys.q0 t₀ * Real.exp (-D.mu * (t - t₀)) := by
  have hω' := hω
  obtain ⟨-, hss, -, -, hQ, ⟨nT, hnT⟩, -, -, -⟩ := hω'
  have hφ1 : ∀ k, 1 ≤ φ k := fun k => hφ₀.trans (hφ.monotone (Nat.zero_le k))
  obtain ⟨i0, hi0, hj⟩ := hj
  have hdj : D.Δ ∣ j := hj ▸ Dvd.intro_left _ rfl
  have hj1 : 1 ≤ j := hj ▸ Nat.mul_le_mul hi0 D.one_le_Δ
  have hμ := D.mu_pos
  have ht0T : t₀ ∈ Icc 0 D.T := ⟨ht₀, ht₀₁.le.trans ht₁⟩
  have hcont : ∀ i, ContinuousOn (fun t => y t i) (Icc 0 D.T) := fun i => by
    obtain ⟨K, hK⟩ := hQ.2 φ hφ y ha i
    exact hK.continuousOn
  have hlim : ∀ i, ∀ t ∈ Icc 0 D.T, Tendsto (fun k => sys.q (φ k) ω t i) atTop (𝓝 (y t i)) :=
    fun i t ht => (ha i).tendsto_at ht
  have hocc : ∀ k, ∀ t ∈ Icc 0 D.T, sys.q (φ k) ω t ∈ OccupancySpace :=
    fun k t ht => (hss (φ k) (hφ1 k)).1.2.2.1 t ht
  have hy0 : ∀ t ∈ Icc 0 D.T, ∀ i, 0 ≤ y t i := fun t ht i =>
    ge_of_tendsto (hlim i t ht) (Eventually.of_forall fun k => ((hocc k t ht).2.1 i).1)
  have hyanti : ∀ t ∈ Icc 0 D.T, ∀ i, y t (i + 1) ≤ y t i := fun t ht i =>
    le_of_tendsto_of_tendsto (hlim (i + 1) t ht) (hlim i t ht)
      (Eventually.of_forall fun k => (hocc k t ht).2.2 i)
  have hev : ∀ᶠ k in atTop, nT ≤ φ k := hφ.tendsto_atTop.eventually (eventually_ge_atTop nT)
  have hqz : ∀ k, nT ≤ φ k → ∀ t ∈ Icc 0 D.T, ∀ i, BT + 1 ≤ i → sys.q (φ k) ω t i = 0 := by
    intro k hk t ht i hi
    have h0 := (hnT (φ k) hk t ht).1
    have h1 := antitone_nat_of_succ_le (hocc k t ht).2.2 hi
    have h2 := ((hocc k t ht).2.1 i).1
    linarith
  have hyz : ∀ t ∈ Icc 0 D.T, ∀ i, BT + 1 ≤ i → y t i = 0 := fun t ht i hi =>
    tendsto_nhds_unique (hlim i t ht) (tendsto_const_nhds.congr' (by
      filter_upwards [hev] with k hk; exact (hqz k hk t ht i hi).symm))
  -- part 1: the limit ODE above `j`
  have hint := inteq sys BT ω hω φ hφ (hφ1 0) hα y ha hcont j hdj t₀ t₁ ht₀ ht₀₁ ht₁ hb
  have hsub : Icc t₀ t₁ ⊆ Icc 0 D.T := Icc_subset_Icc ht₀ ht₁
  have hderiv : ∀ i, j < i → ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s => y s i) (-(D.mu * i) * (y t i - y t (i + 1))) t := by
    intro i hi t ht
    set g : ℝ → ℝ := fun s => D.mu * i * (y s i - y s (i + 1)) with hg
    have hgc : ContinuousOn g (Icc 0 D.T) :=
      continuousOn_const.mul ((hcont i).sub (hcont (i + 1)))
    have hgint : IntervalIntegrable g volume t₀ t :=
      (hgc.mono (by rw [uIcc_of_le ht.1.le]
                    exact (Icc_subset_Icc le_rfl ht.2.le).trans hsub)).intervalIntegrable
    have hgca : ContinuousAt g t :=
      hgc.continuousAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
    have hsm : StronglyMeasurableAtFilter g (𝓝 t) volume :=
      (hgc.mono (Ioo_subset_Icc_self.trans hsub)).stronglyMeasurableAtFilter isOpen_Ioo t ht
    have hF := intervalIntegral.integral_hasDerivAt_right hgint hsm hgca
    have h2 := (hasDerivAt_const t (y t₀ i)).sub hF
    have heq : (fun s => y s i) =ᶠ[𝓝 t] (fun s => y t₀ i - ∫ r in t₀..s, g r) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hint i hi s ⟨hs.1.le, hs.2.le⟩
    have h3 := h2.congr_of_eventuallyEq heq
    have e : -(D.mu * i) * (y t i - y t (i + 1)) = 0 - g t := by simp only [hg]; ring
    rw [e]; exact h3
  -- part 2: the tail mass
  set N := BT + 1 with hN
  set v : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N, y t (i + (j + 1)) with hv
  refine ⟨hderiv, v, ?_, ?_⟩
  · have h1 := tuo_sum (fun i k t => sys.q (φ k) ω t (i + (j + 1))) (fun i t => y t (i + (j + 1)))
      (Icc 0 D.T) (fun i => ha (i + (j + 1))) (Finset.range N)
    refine h1.congr ?_
    filter_upwards [hev] with k hk t ht
    simp only [System.tailMass]
    refine (tsum_eq_sum (s := Finset.range N) (fun b hb => ?_)).symm
    rw [Finset.mem_range] at hb
    exact hqz k hk t ht _ (by omega)
  · -- `u(t₀) = ∑_{i ≤ BT+1} y(t₀, i)` by Proposition 8
    set U0 := ∑ i ∈ Finset.range N, y t₀ (i + 1) with hU0
    have hUeq : D.fluidU sys.q0 t₀ = U0 := by
      have hU := ((proposition_8 D sys BT ω hω).tendsto_at ht0T).comp hφ.tendsto_atTop
      have hS : Tendsto (fun k => ∑ i ∈ Finset.range N, sys.q (φ k) ω t₀ (i + 1)) atTop (𝓝 U0) :=
        tendsto_finsetSum _ (fun i _ => hlim (i + 1) t₀ ht0T)
      refine tendsto_nhds_unique (hU.congr' ?_) hS
      filter_upwards [hev] with k hk
      simp only [Function.comp_apply, System.totalMass]
      refine tsum_eq_sum (s := Finset.range N) (fun b hb => ?_)
      rw [Finset.mem_range] at hb
      exact hqz k hk t₀ ht0T _ (by omega)
    have hy1 : 0 < y t₀ 1 := by
      by_contra h; push Not at h
      have : U0 = 0 := by
        rw [hU0]
        apply Finset.sum_eq_zero
        intro i _
        have a := antitone_nat_of_succ_le (hyanti t₀ ht0T) (show 1 ≤ i + 1 by omega)
        linarith [hy0 t₀ ht0T (i + 1)]
      rw [hUeq, this] at hu; exact lt_irrefl _ hu
    have hvU : v t₀ + y t₀ 1 ≤ U0 := by
      have e1 : v t₀ ≤ ∑ i ∈ Finset.range N, y t₀ (i + 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact antitone_nat_of_succ_le (hyanti t₀ ht0T) (by omega)
      have e2 : ∑ i ∈ Finset.range N, y t₀ (i + 2) = ∑ i ∈ Finset.range BT, y t₀ (i + 2) := by
        rw [hN, Finset.sum_range_succ, hyz t₀ ht0T (BT + 2) (by omega), add_zero]
      have e3 : U0 = ∑ i ∈ Finset.range BT, y t₀ (i + 2) + y t₀ 1 := by
        rw [hU0, hN, Finset.sum_range_succ']
      linarith
    -- `w(t) = v(t) e^{µ (t - t₀)}` is nonincreasing on `[t₀, t₁]`
    set w : ℝ → ℝ := fun t => v t * Real.exp (D.mu * (t - t₀)) with hw
    have hvc : ContinuousOn v (Icc 0 D.T) :=
      continuousOn_finsetSum _ (fun i _ => hcont (i + (j + 1)))
    have hwc : ContinuousOn w (Icc t₀ t₁) :=
      (hvc.mono hsub).mul (by fun_prop)
    set v' : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N,
      (-(D.mu * ((i + (j + 1) : ℕ) : ℝ)) * (y t (i + (j + 1)) - y t (i + (j + 1) + 1))) with hv'
    have hvd : ∀ t ∈ Ioo t₀ t₁, HasDerivAt v (v' t) t := by
      intro t ht
      have := HasDerivAt.fun_sum (u := Finset.range N)
        (fun i _ => hderiv (i + (j + 1)) (by omega) t ht)
      exact this
    have hv'le : ∀ t ∈ Ioo t₀ t₁, v' t + D.mu * v t ≤ 0 := by
      intro t ht
      have htT : t ∈ Icc 0 D.T := hsub ⟨ht.1.le, ht.2.le⟩
      have hab := abel_id (fun m => y t (m + (j + 1))) ((j : ℝ) + 1) N
      have hzN : y t (N + (j + 1)) = 0 := hyz t htT _ (by omega)
      have hz0 := hy0 t htT (0 + (j + 1))
      rw [hzN] at hab
      have hS : v' t = -D.mu * ∑ i ∈ Finset.range N, ((j : ℝ) + 1 + i) *
          (y t (i + (j + 1)) - y t (i + 1 + (j + 1))) := by
        rw [hv', Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [show i + 1 + (j + 1) = i + (j + 1) + 1 by omega]
        push_cast; ring
      rw [hS, hab]
      have : 0 ≤ ((j : ℝ) + 1 - 1) * y t (0 + (j + 1)) := by
        apply mul_nonneg _ hz0; simp
      simp only [hv]
      nlinarith
    have hanti : AntitoneOn w (Icc t₀ t₁) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁) hwc
        (f' := fun t => (v' t + D.mu * v t) * Real.exp (D.mu * (t - t₀)))
      · intro t ht
        rw [interior_Icc] at ht
        have h1 := hvd t ht
        have h2 : HasDerivAt (fun s => Real.exp (D.mu * (s - t₀)))
            (Real.exp (D.mu * (t - t₀)) * D.mu) t := by
          have := ((hasDerivAt_id t).sub_const t₀).const_mul D.mu
          simpa using this.exp
        have h3 := h1.mul h2
        refine (h3.congr_deriv ?_).hasDerivWithinAt
        ring
      · intro t ht
        rw [interior_Icc] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (hv'le t ht) (Real.exp_pos _).le
    intro t ht
    have hwt := hanti ⟨le_rfl, ht₀₁.le⟩ ht ht.1
    simp only [hw, sub_self, mul_zero, Real.exp_zero, mul_one] at hwt
    have hvt : v t = v t * Real.exp (D.mu * (t - t₀)) * Real.exp (-D.mu * (t - t₀)) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    have he := Real.exp_pos (-D.mu * (t - t₀))
    rw [hUeq]
    calc v t = v t * Real.exp (D.mu * (t - t₀)) * Real.exp (-D.mu * (t - t₀)) := hvt
      _ ≤ v t₀ * Real.exp (-D.mu * (t - t₀)) := mul_le_mul_of_nonneg_right hwt he.le
      _ < U0 * Real.exp (-D.mu * (t - t₀)) := by
          apply mul_lt_mul_of_pos_right _ he; linarith

end UnknownLoads.Refined.P9


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P10

open UnknownLoads.Refined UnknownLoads.Refined.Ev UnknownLoads.Refined.P9

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

/-- One arrival when every column `j ≥ L + Δ` is filled below `c < αₙ`, `c < 1 − 1/n`: the
threshold cannot rise above `L`, and it drops by `Δ` if it was above `L`. -/
lemma desc_step (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hdvd : D.Δ ∣ sys.ℓInit n ω) {L : ℕ} (hL : D.Δ ∣ L)
    {c : ℝ} (hcα : c < α n) (hcn : c < 1 - 1 / (n : ℝ)) {ts τ : ℝ} (hts : 0 ≤ ts)
    (hτ : τ ∈ Ioc ts D.T) (harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ)
    (hq : ∀ s ∈ Ico ts τ, ∀ j, L + D.Δ ≤ j → sys.q n ω s j ≤ c) :
    sys.ℓ n ω τ ≤ max L (Function.leftLim (sys.ℓ n ω) τ - D.Δ) := by
  have hτI : τ ∈ Ioc 0 D.T := ⟨hts.trans_lt hτ.1, hτ.2⟩
  obtain ⟨-, -, -, -, hℓ⟩ := arrival_jump hn hsol hsimp hτI harr
  set l' := Function.leftLim (sys.ℓ n ω) τ with hl'
  set Q' := Primitives.qLeft (sys.q n ω) τ with hQ'
  obtain ⟨s1, hs1, h1⟩ := left_const hsol hτI l'
  obtain ⟨s2, hs2, h2⟩ := left_const hsol hτI (l' + D.Δ)
  set s := max (max s1 s2) ts with hs
  have hsτ : s < τ := max_lt (max_lt hs1.2 hs2.2) hτ.1
  have hsa : s ∈ Ico s1 τ := ⟨(le_max_left _ _).trans (le_max_left _ _), hsτ⟩
  have hsb : s ∈ Ico s2 τ := ⟨(le_max_right _ _).trans (le_max_left _ _), hsτ⟩
  have hq1 : sys.q n ω s l' = Q' l' := (h1 s hsa).2.2.1
  have hℓs : sys.ℓ n ω s = l' := (h1 s hsa).2.2.2.1
  have hq2 : sys.q n ω s (l' + D.Δ) = Q' (l' + D.Δ) := (h2 s hsb).2.2.1
  have hsT : s ∈ Icc 0 D.T := ⟨hts.trans (le_max_right _ _), hsτ.le.trans hτ.2⟩
  have hdl : D.Δ ∣ l' := hℓs ▸ ell_dvd hsol hdvd hsT
  have hsI : s ∈ Ico ts τ := ⟨le_max_right _ _, hsτ⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1 : c < 1 := by have : 0 < 1 / (n : ℝ) := by positivity
                         linarith
  -- no increase when `l' ≥ L`
  have hnoinc : L ≤ l' → ¬ (Q' l' = 1 ∧ (n : ℝ) * Q' (l' + D.Δ) ≥ (n : ℝ) - 1) := by
    intro hLl ⟨_, h⟩
    have hle : Q' (l' + D.Δ) ≤ c := by rw [← hq2]; exact hq s hsI _ (by omega)
    have : (n : ℝ) * Q' (l' + D.Δ) ≤ (n : ℝ) * c := mul_le_mul_of_nonneg_left hle hnpos.le
    have : (n : ℝ) * c < (n : ℝ) - 1 := by
      have := mul_lt_mul_of_pos_left hcn hnpos
      rw [mul_sub, mul_one, mul_one_div_cancel hnpos.ne'] at this; linarith
    linarith
  by_cases hLl : l' ≤ L
  · rcases eq_or_lt_of_le hLl with heq | hlt
    · rw [if_neg (hnoinc heq.ge)] at hℓ
      have : (sys.ℓ n ω τ : ℝ) ≤ l' := by
        split_ifs at hℓ <;> nlinarith [show (0 : ℝ) ≤ D.Δ from by positivity]
      have : sys.ℓ n ω τ ≤ l' := by exact_mod_cast this
      exact le_max_of_le_left (by omega)
    · have h3 := dvd_add_le hdl hL hlt
      have : (sys.ℓ n ω τ : ℝ) ≤ l' + D.Δ := by
        split_ifs at hℓ <;> nlinarith [show (0 : ℝ) ≤ D.Δ from by positivity]
      have : sys.ℓ n ω τ ≤ l' + D.Δ := by exact_mod_cast this
      exact le_max_of_le_left (by omega)
  · push Not at hLl
    have h3 := dvd_add_le hL hdl hLl
    have hql : Q' l' ≤ c := by rw [← hq1]; exact hq s hsI _ h3
    rw [if_neg (hnoinc hLl.le), if_pos (hql.trans hcα.le)] at hℓ
    have : (sys.ℓ n ω τ : ℝ) + D.Δ = l' := by linarith
    have : sys.ℓ n ω τ + D.Δ = l' := by exact_mod_cast this
    exact le_max_of_le_right (by omega)

/-- Iterating `desc_step`: on `[ts, te]`, `ℓ(t) ≤ max(L, ℓ(s) − (𝒩(t) − 𝒩(s))Δ)`. -/
lemma desc (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hdvd : D.Δ ∣ sys.ℓInit n ω) {L : ℕ} (hL : D.Δ ∣ L)
    {c : ℝ} (hcα : c < α n) (hcn : c < 1 - 1 / (n : ℝ)) {ts te : ℝ} (hts : 0 ≤ ts)
    (hte : te ≤ D.T) (hq : ∀ s ∈ Icc ts te, ∀ j, L + D.Δ ≤ j → sys.q n ω s j ≤ c) :
    ∀ (d : ℕ) {s t : ℝ}, ts ≤ s → s ≤ t → t ≤ te →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d →
      sys.ℓ n ω t ≤ max L (sys.ℓ n ω s - (sys.arrivals n ω t - sys.arrivals n ω s) * D.Δ) := by
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hd
    have hmono := N_mono sys.toPrimitives n ω (hts.trans hs) hst (ht.trans hte)
    have heq : sys.arrivals n ω s = sys.arrivals n ω t := by omega
    obtain ⟨hℓ, -⟩ := no_arrival hsol (hts.trans hs) hst (ht.trans hte) heq
    rw [hℓ, heq, Nat.sub_self, zero_mul, Nat.sub_zero]; exact le_max_right _ _
  | succ d ih =>
    intro s t hs hst ht hd
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · obtain ⟨hℓ, -⟩ := no_arrival hsol (hts.trans hs) hst (ht.trans hte) heq
      rw [hℓ, heq, Nat.sub_self, zero_mul, Nat.sub_zero]; exact le_max_right _ _
    · have hmono := N_mono sys.toPrimitives n ω (hts.trans hs) hst (ht.trans hte)
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ := next_arrival (hts.trans hs) hst (ht.trans hte) hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨(hts.trans hs).trans_lt hτ.1, hτ.2.trans (ht.trans hte)⟩
      -- the jump at `τ` is by one
      obtain ⟨-, -, ⟨s0, hs0, h0⟩, -, -⟩ := arrival_jump hn hsol hsimp hτT harr
      set s' := max s0 s with hs'
      have hs'1 : s' ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
      have hs'2 : s' ∈ Ico s τ := ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩
      have hN1 : sys.arrivals n ω τ = sys.arrivals n ω s + 1 := by
        rw [← h0 s' hs'1, hconst s' hs'2]
      -- `ℓ(τ⁻) = ℓ(s)`
      have hℓL : Function.leftLim (sys.ℓ n ω) τ = sys.ℓ n ω s := by
        obtain ⟨s1, hs1, h1⟩ := left_const hsol hτT 0
        set s'' := max s1 s with hs''
        have hI1 : s'' ∈ Ico s1 τ := ⟨le_max_left _ _, max_lt hs1.2 hτ.1⟩
        have hI2 : s'' ∈ Ico s τ := ⟨le_max_right _ _, max_lt hs1.2 hτ.1⟩
        rw [← (h1 s'' hI1).2.2.2.1]
        exact (no_arrival hsol (hts.trans hs) hI2.1 (hI2.2.le.trans hτT.2)
          (hconst s'' hI2).symm).1
      have hstep := desc_step hn hsol hsimp hdvd hL hcα hcn hts ⟨hs.trans_lt hτ.1, hτT.2⟩ harr
        (fun r hr j hj => hq r ⟨hr.1, hr.2.le.trans (hτ.2.trans ht)⟩ j hj)
      rw [hℓL] at hstep
      have hmono2 := N_mono sys.toPrimitives n ω (hts.trans hs |>.trans hτ.1.le) hτ.2 (ht.trans hte)
      have hih := ih (hs.trans hτ.1.le) hτ.2 ht (by omega)
      rw [hN1] at hih hmono2
      -- combine
      set k := sys.arrivals n ω t - sys.arrivals n ω s with hk
      have hk1 : sys.arrivals n ω t - (sys.arrivals n ω s + 1) = k - 1 := by omega
      rw [hk1] at hih
      have hkpos : 1 ≤ k := by omega
      have e : (k - 1) * D.Δ + D.Δ = k * D.Δ := by
        rw [← Nat.succ_mul]; congr 1; omega
      rcases le_or_gt (sys.ℓ n ω τ) L with h | h
      · have : sys.ℓ n ω τ - (k - 1) * D.Δ ≤ L := (Nat.sub_le _ _).trans h
        exact hih.trans (max_le le_rfl this |>.trans (le_max_left _ _))
      · have h2 : sys.ℓ n ω τ ≤ sys.ℓ n ω s - D.Δ := by
          rcases le_max_iff.mp hstep with h3 | h3
          · omega
          · exact h3
        refine hih.trans (max_le_max le_rfl ?_)
        omega

section fluid

lemma rho_integrableOn (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ D.T) :
    IntegrableOn D.rho (Icc s t) volume := by
  refine Measure.integrableOn_of_bounded (M := |D.C| / D.mu) (by simp) ?_ ?_
  · exact ((D.lam_measurable.div_const D.mu)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro r hr
    have h0 := D.lam_nonneg r ⟨hs.trans hr.1, hr.2.trans ht⟩
    have h1 := D.lam_le r ⟨hs.trans hr.1, hr.2.trans ht⟩
    simp only [LoadData.rho, Real.norm_eq_abs, abs_div, abs_of_pos D.mu_pos]
    exact div_le_div_of_nonneg_right (by rw [abs_of_nonneg h0]; exact h1.trans (le_abs_self _))
      D.mu_pos.le

lemma kernel_intervalIntegrable (D : LoadData) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ D.T) :
    IntervalIntegrable (fun r => D.rho r * D.mu * Real.exp (-D.mu * (t - r))) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
  have h := (rho_integrableOn D hs ht).mul_continuousOn
    (g' := fun r => D.mu * Real.exp (-D.mu * (t - r))) (by fun_prop) isCompact_Icc
  refine h.congr_fun (fun r _ => ?_) measurableSet_Icc
  simp only; ring

/-- `u(t) = u(s) e^{-µ(t-s)} + ∫_s^t ρ(r) µ e^{-µ(t-r)} dr` for `0 ≤ s ≤ t ≤ T`. -/
lemma fluid_split (D : LoadData) (q0 : ℕ → ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ D.T) :
    D.fluidU q0 t = D.fluidU q0 s * Real.exp (-D.mu * (t - s)) +
      ∫ r in s..t, D.rho r * D.mu * Real.exp (-D.mu * (t - r)) := by
  unfold LoadData.fluidU
  have h1 : IntervalIntegrable (fun r => D.rho r * D.mu * Real.exp (-D.mu * (t - r))) volume 0 s :=
    (kernel_intervalIntegrable D le_rfl (hs.trans hst) ht).mono_set (by
      rw [uIcc_of_le hs, uIcc_of_le (hs.trans hst)]; exact Icc_subset_Icc le_rfl hst)
  have h2 := kernel_intervalIntegrable D hs hst ht
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h3 : (∫ r in (0:ℝ)..s, D.rho r * D.mu * Real.exp (-D.mu * (t - r))) =
      (∫ r in (0:ℝ)..s, D.rho r * D.mu * Real.exp (-D.mu * (s - r))) *
        Real.exp (-D.mu * (t - s)) := by
    rw [← intervalIntegral.integral_mul_const]
    congr 1; ext r
    rw [show -D.mu * (t - r) = -D.mu * (s - r) + -D.mu * (t - s) by ring, Real.exp_add]; ring
  rw [h3]
  have h4 : Real.exp (-D.mu * t) = Real.exp (-D.mu * s) * Real.exp (-D.mu * (t - s)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h4]; ring

lemma kernel_const_integral (D : LoadData) (c s t : ℝ) :
    (∫ r in s..t, c * D.mu * Real.exp (-D.mu * (t - r))) =
      c * (1 - Real.exp (-D.mu * (t - s))) := by
  have hd : ∀ r ∈ uIcc s t, HasDerivAt (fun r => c * Real.exp (-D.mu * (t - r)))
      (c * D.mu * Real.exp (-D.mu * (t - r))) r := by
    intro r _
    have h := ((((hasDerivAt_id' r).const_sub t).const_mul (-D.mu)).exp).const_mul c
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp; ring


/-- (15): if `ρ ≤ c` on `[s, t]` then `u(t) ≤ c + (u(s) - c) e^{-µ(t-s)}`. -/
lemma fluid_upper (D : LoadData) (q0 : ℕ → ℝ) {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ D.T) (hc : ∀ r ∈ Icc s t, D.rho r ≤ c) :
    D.fluidU q0 t ≤ c + (D.fluidU q0 s - c) * Real.exp (-D.mu * (t - s)) := by
  rw [fluid_split D q0 hs hst ht]
  have hmono : (∫ r in s..t, D.rho r * D.mu * Real.exp (-D.mu * (t - r))) ≤
      ∫ r in s..t, c * D.mu * Real.exp (-D.mu * (t - r)) := by
    apply intervalIntegral.integral_mono_on hst
    · exact kernel_intervalIntegrable D hs hst ht
    · apply Continuous.intervalIntegrable; fun_prop
    · intro r hr
      have := hc r hr
      have hp : 0 ≤ D.mu * Real.exp (-D.mu * (t - r)) := by
        have := D.mu_pos; positivity
      nlinarith
  rw [kernel_const_integral] at hmono
  nlinarith

end fluid

/-- `j q(j) ≤ u` for `q ∈ Q` vanishing beyond `B`: the bound `q(j) ≤ u/j`. -/
lemma mul_q_le_total {q : ℕ → ℝ} (hq : q ∈ OccupancySpace) {B : ℕ} (_hB : q (B + 1) = 0)
    {j : ℕ} (hj : j ≤ B) : (j : ℝ) * q j ≤ ∑ i ∈ Finset.range (B + 1), q (i + 1) := by
  have hanti := antitone_nat_of_succ_le hq.2.2
  calc (j : ℝ) * q j = ∑ _i ∈ Finset.range j, q j := by simp
    _ ≤ ∑ i ∈ Finset.range j, q (i + 1) :=
        Finset.sum_le_sum (fun i hi => hanti (by rw [Finset.mem_range] at hi; omega))
    _ ≤ ∑ i ∈ Finset.range (B + 1), q (i + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun i _ _ => (hq.2.1 _).1)

/-- Step 2 of Proposition 10: from `a + σ₁` on (`σ₁ > σ_bd`), the columns `j ≥ (m+1)Δ` are
below a constant `c < 1` for all large `n`. -/
lemma col_bound (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (m : ℕ) (a b : ℝ) (hbd : D.IsBounded sys.q0 m a b)
    (σ1 : ℝ) (hσ1pos' : D.sigmaBd sys.q0 a b m < σ1)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc (a + σ1) b, ∀ j,
      m * D.Δ + D.Δ ≤ j → sys.q n ω t j ≤ c := by
  obtain ⟨ha0, hab, hbT, hmρ, hρM, -⟩ := hbd
  have hω' := hω
  obtain ⟨-, hss, -, -, -, ⟨nT, hnT⟩, -, -, -⟩ := hω'
  have hμ := D.mu_pos
  set ρmax := D.rhoMax a b with hρmax
  set ρmin := D.rhoMin a b with hρmin
  set uA := D.fluidU sys.q0 a with huA
  set r : ℝ := ((m : ℝ) + 1) * D.Δ with hr
  set sB := D.sigmaBd sys.q0 a b m with hsB
  have hsB0 : 0 ≤ sB := by
    simp only [hsB, LoadData.sigmaBd]; split_ifs
    · exact mul_nonneg (by positivity) (le_max_right _ _)
    · exact le_rfl
  have hσ1pos : sB < σ1 := hσ1pos'
  have hσ1nn : 0 ≤ σ1 := by linarith
  -- bounds on `ρ` over `[a, b]`
  have hρbdd : BddAbove (D.rho '' Icc a b) := ⟨D.C / D.mu, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div_of_nonneg_right (D.lam_le x ⟨ha0.trans hx.1, hx.2.trans hbT⟩) hμ.le⟩
  have hρle : ∀ x ∈ Icc a b, D.rho x ≤ ρmax := fun x hx =>
    le_csSup hρbdd (mem_image_of_mem _ hx)
  have hρbdd' : BddBelow (D.rho '' Icc a b) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (D.lam_nonneg x ⟨ha0.trans hx.1, hx.2.trans hbT⟩) hμ.le⟩
  have hρge : ∀ x ∈ Icc a b, ρmin ≤ D.rho x := fun x hx =>
    csInf_le hρbdd' (mem_image_of_mem _ hx)
  have hmΔ : (0 : ℝ) ≤ (m : ℝ) * D.Δ := by positivity
  have hρmin0 : 0 < ρmin := lt_of_le_of_lt hmΔ hmρ
  have hρmax0 : 0 ≤ ρmax :=
    (hρmin0.le.trans (hρge a ⟨le_rfl, hab⟩)).trans (hρle a ⟨le_rfl, hab⟩)
  have hr0 : 0 < r := by
    have : (1 : ℝ) ≤ D.Δ := by exact_mod_cast D.one_le_Δ
    rw [hr]; positivity
  -- the fluid mass is below `U* < r` on `[a + σ₁, b]`
  set Ust := ρmax + max (uA - ρmax) 0 * Real.exp (-D.mu * σ1) with hUst
  have hUr : Ust < r := by
    by_cases hcase : ρmax < uA
    · have hX : 0 < (uA - ρmax) / (r - ρmax) := div_pos (by linarith) (by linarith)
      have hsBv : sB = 1 / D.mu * max (Real.log ((uA - ρmax) / (r - ρmax))) 0 := by
        rw [hsB]; unfold LoadData.sigmaBd; rw [if_pos hcase]
      have hL : Real.log ((uA - ρmax) / (r - ρmax)) ≤ D.mu * sB := by
        rw [hsBv, ← mul_assoc, mul_one_div_cancel hμ.ne', one_mul]; exact le_max_left _ _
      have hlog : Real.log ((uA - ρmax) / (r - ρmax)) < D.mu * σ1 :=
        hL.trans_lt (mul_lt_mul_of_pos_left hσ1pos hμ)
      have hexp : (uA - ρmax) / (r - ρmax) < Real.exp (D.mu * σ1) := by
        rw [← Real.exp_log hX]; exact Real.exp_lt_exp.mpr hlog
      rw [hUst, max_eq_left (by linarith)]
      have h1 := (div_lt_iff₀ (by linarith : 0 < r - ρmax)).mp hexp
      have he : Real.exp (-D.mu * σ1) * Real.exp (D.mu * σ1) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (-D.mu * σ1)
      have h2 := mul_lt_mul_of_pos_left h1 hpos
      rw [← mul_assoc, he, one_mul] at h2
      linarith
    · push Not at hcase
      rw [hUst, max_eq_right (by linarith), zero_mul, add_zero]; exact hρM
  have hu_le : ∀ t ∈ Icc (a + σ1) b, D.fluidU sys.q0 t ≤ Ust := by
    intro t ht
    have h := fluid_upper D sys.q0 (s := a) (t := t) (c := ρmax) ha0 (by linarith [ht.1])
      (ht.2.trans hbT) (fun x hx => hρle x ⟨hx.1, hx.2.trans ht.2⟩)
    have he : Real.exp (-D.mu * (t - a)) ≤ Real.exp (-D.mu * σ1) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have h0 : (uA - ρmax) * Real.exp (-D.mu * (t - a)) ≤
        max (uA - ρmax) 0 * Real.exp (-D.mu * σ1) :=
      calc (uA - ρmax) * Real.exp (-D.mu * (t - a))
          ≤ max (uA - ρmax) 0 * Real.exp (-D.mu * (t - a)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ max (uA - ρmax) 0 * Real.exp (-D.mu * σ1) :=
            mul_le_mul_of_nonneg_left he (le_max_right _ _)
    rw [hUst]; linarith
  set ε := (r - Ust) / 2 with hε
  have hεpos : 0 < ε := by linarith
  set c := (Ust + ε) / r with hc
  have hUst0 : 0 ≤ Ust := by
    have := mul_nonneg (le_max_right (uA - ρmax) 0) (Real.exp_pos (-D.mu * σ1)).le
    linarith
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hr0.le
  have hc1 : c < 1 := by rw [hc, div_lt_one hr0]; linarith
  have E2 := Metric.tendstoUniformlyOn_iff.mp (proposition_8 D sys BT ω hω) ε hεpos
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (E2.and (eventually_ge_atTop (max nT 1)))
  refine ⟨c, hc0, hc1, N0, fun n hn => ?_⟩
  obtain ⟨e2, e1⟩ := hN0 n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) e1
  have hnT' : nT ≤ n := le_trans (le_max_left _ _) e1
  obtain ⟨hsol, -⟩ := hss n hn1
  intro s hs j hj
  have hsT : s ∈ Icc 0 D.T := ⟨by linarith [hs.1], hs.2.trans hbT⟩
  have hQ := hsol.2.2.1 s hsT
  have hB := (hnT n hnT' s hsT).1
  by_cases hjB : BT + 1 ≤ j
  · have := antitone_nat_of_succ_le hQ.2.2 hjB
    have := (hQ.2.1 j).1
    linarith
  · push Not at hjB
    have h1 := mul_q_le_total hQ hB (show j ≤ BT by omega)
    have htot : sys.totalMass n ω s = ∑ i ∈ Finset.range (BT + 1), sys.q n ω s (i + 1) := by
      unfold System.totalMass
      refine tsum_eq_sum (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have := antitone_nat_of_succ_le hQ.2.2 (show BT + 1 ≤ i + 1 by omega)
      have := (hQ.2.1 (i + 1)).1
      linarith
    have h2 := e2 s hsT
    rw [Real.dist_eq, abs_lt] at h2
    have h3 := hu_le s hs
    have hjr : r ≤ (j : ℝ) := by
      have : ((m * D.Δ + D.Δ : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
      push_cast at this; rw [hr]; linarith
    have hqj := (hQ.2.1 j).1
    rw [hc, le_div_iff₀ hr0]
    have : sys.q n ω s j * r ≤ sys.q n ω s j * j := mul_le_mul_of_nonneg_left hjr hqj
    rw [← htot] at h1
    linarith

theorem prop10 (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα_lim : Tendsto α atTop (𝓝 1))
    (hα_rate : ∃ κ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) ^ γ₀ * (1 - α n))
    (m : ℕ) (a b : ℝ) (hbd : D.IsBounded sys.q0 m a b)
    (σ : ℝ) (hσ : D.sigmaBd sys.q0 a b m < σ)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω) :
    ∃ nbd : ℕ, ∀ n ≥ nbd, ∀ t ∈ Icc (a + σ) b, sys.ℓ n ω t ≤ m * D.Δ := by
  by_cases hσb : b < a + σ
  · exact ⟨0, fun n _ t ht => absurd (ht.1.trans ht.2) (by linarith)⟩
  push Not at hσb
  obtain ⟨ha0, hab, hbT, hmρ, hρM, -⟩ := hbd
  have hω' := hω
  obtain ⟨hinitω, hss, -, -, -, ⟨nT, hnT⟩, -, h12a, -⟩ := hω'
  have hμ := D.mu_pos
  set ρmax := D.rhoMax a b with hρmax
  set ρmin := D.rhoMin a b with hρmin
  set uA := D.fluidU sys.q0 a with huA
  set r : ℝ := ((m : ℝ) + 1) * D.Δ with hr
  set sB := D.sigmaBd sys.q0 a b m with hsB
  have hsB0 : 0 ≤ sB := by
    simp only [hsB, LoadData.sigmaBd]; split_ifs
    · exact mul_nonneg (by positivity) (le_max_right _ _)
    · exact le_rfl
  set σ1 := (sB + σ) / 2 with hσ1
  set δ := (σ - sB) / 2 with hδ
  have hδpos : 0 < δ := by linarith
  have hσ1pos : sB < σ1 := by linarith
  have hσ1δ : σ1 + δ = σ := by rw [hσ1, hδ]; ring
  have hσ1nn : 0 ≤ σ1 := by linarith
  -- bounds on `ρ` over `[a, b]`
  have hρbdd : BddAbove (D.rho '' Icc a b) := ⟨D.C / D.mu, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div_of_nonneg_right (D.lam_le x ⟨ha0.trans hx.1, hx.2.trans hbT⟩) hμ.le⟩
  have hρle : ∀ x ∈ Icc a b, D.rho x ≤ ρmax := fun x hx =>
    le_csSup hρbdd (mem_image_of_mem _ hx)
  have hρbdd' : BddBelow (D.rho '' Icc a b) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (D.lam_nonneg x ⟨ha0.trans hx.1, hx.2.trans hbT⟩) hμ.le⟩
  have hρge : ∀ x ∈ Icc a b, ρmin ≤ D.rho x := fun x hx =>
    csInf_le hρbdd' (mem_image_of_mem _ hx)
  have hmΔ : (0 : ℝ) ≤ (m : ℝ) * D.Δ := by positivity
  have hρmin0 : 0 < ρmin := lt_of_le_of_lt hmΔ hmρ
  have hρmax0 : 0 ≤ ρmax :=
    (hρmin0.le.trans (hρge a ⟨le_rfl, hab⟩)).trans (hρle a ⟨le_rfl, hab⟩)
  have hr0 : 0 < r := by
    have : (1 : ℝ) ≤ D.Δ := by exact_mod_cast D.one_le_Δ
    rw [hr]; positivity
  -- the fluid mass is below `U* < r` on `[a + σ₁, b]`
  set Ust := ρmax + max (uA - ρmax) 0 * Real.exp (-D.mu * σ1) with hUst
  have hUr : Ust < r := by
    by_cases hcase : ρmax < uA
    · have hX : 0 < (uA - ρmax) / (r - ρmax) := div_pos (by linarith) (by linarith)
      have hsBv : sB = 1 / D.mu * max (Real.log ((uA - ρmax) / (r - ρmax))) 0 := by
        rw [hsB]; unfold LoadData.sigmaBd; rw [if_pos hcase]
      have hL : Real.log ((uA - ρmax) / (r - ρmax)) ≤ D.mu * sB := by
        rw [hsBv, ← mul_assoc, mul_one_div_cancel hμ.ne', one_mul]; exact le_max_left _ _
      have hlog : Real.log ((uA - ρmax) / (r - ρmax)) < D.mu * σ1 :=
        hL.trans_lt (mul_lt_mul_of_pos_left hσ1pos hμ)
      have hexp : (uA - ρmax) / (r - ρmax) < Real.exp (D.mu * σ1) := by
        rw [← Real.exp_log hX]; exact Real.exp_lt_exp.mpr hlog
      rw [hUst, max_eq_left (by linarith)]
      have h1 := (div_lt_iff₀ (by linarith : 0 < r - ρmax)).mp hexp
      have he : Real.exp (-D.mu * σ1) * Real.exp (D.mu * σ1) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (-D.mu * σ1)
      have h2 := mul_lt_mul_of_pos_left h1 hpos
      rw [← mul_assoc, he, one_mul] at h2
      linarith
    · push Not at hcase
      rw [hUst, max_eq_right (by linarith), zero_mul, add_zero]; exact hρM
  have hu_le : ∀ t ∈ Icc (a + σ1) b, D.fluidU sys.q0 t ≤ Ust := by
    intro t ht
    have h := fluid_upper D sys.q0 (s := a) (t := t) (c := ρmax) ha0 (by linarith [ht.1])
      (ht.2.trans hbT) (fun x hx => hρle x ⟨hx.1, hx.2.trans ht.2⟩)
    have he : Real.exp (-D.mu * (t - a)) ≤ Real.exp (-D.mu * σ1) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1])
    have h0 : (uA - ρmax) * Real.exp (-D.mu * (t - a)) ≤
        max (uA - ρmax) 0 * Real.exp (-D.mu * σ1) :=
      calc (uA - ρmax) * Real.exp (-D.mu * (t - a))
          ≤ max (uA - ρmax) 0 * Real.exp (-D.mu * (t - a)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ max (uA - ρmax) 0 * Real.exp (-D.mu * σ1) :=
            mul_le_mul_of_nonneg_left he (le_max_right _ _)
    rw [hUst]; linarith
  set ε := (r - Ust) / 2 with hε
  have hεpos : 0 < ε := by linarith
  set c := (Ust + ε) / r with hc
  have hUst0 : 0 ≤ Ust := by
    have := mul_nonneg (le_max_right (uA - ρmax) 0) (Real.exp_pos (-D.mu * σ1)).le
    linarith
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hr0.le
  have hc1 : c < 1 := by rw [hc, div_lt_one hr0]; linarith
  -- enough arrivals in `[a + σ₁, a + σ]`
  set κ1 := D.mu * ρmin * δ with hκ1
  have hκ1pos : 0 < κ1 := by positivity
  have hcum : κ1 ≤ D.cumRate (a + σ) - D.cumRate (a + σ1) := by
    rw [cumRate_sub D (by linarith) (by linarith) (hσb.trans hbT)]
    have hmono := intervalIntegral.integral_mono_on (a := a + σ1) (b := a + σ)
      (f := fun _ => D.mu * ρmin) (g := D.lam) (by linarith) intervalIntegrable_const
      (lam_int D (by linarith) (by linarith) (hσb.trans hbT)) (fun x hx => by
        have h1 := hρge x ⟨by linarith [hx.1], hx.2.trans hσb⟩
        simp only [LoadData.rho] at h1
        rw [le_div_iff₀ hμ] at h1; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    rw [hκ1]
    have : a + σ - (a + σ1) = δ := by linarith
    rw [this] at hmono; linarith
  -- eventual properties
  have E2 := Metric.tendstoUniformlyOn_iff.mp (proposition_8 D sys BT ω hω) ε hεpos
  have E3 := (tendsto_order.1 hα_lim).1 c hc1
  have E4 : ∀ᶠ n : ℕ in atTop, c < 1 - 1 / (n : ℝ) := by
    have h : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
      have := (tendsto_one_div_atTop_nhds_zero_nat).const_sub (1 : ℝ)
      simpa using this
    exact (tendsto_order.1 h).1 c hc1
  have E5 := h12a 0 ⟨le_rfl, by norm_num⟩ (κ1 / 4) (by positivity)
  have E6 : ∀ᶠ n : ℕ in atTop, ((BT : ℝ) + 1) ≤ (n : ℝ) * (κ1 / 2) := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [this.eventually_ge_atTop (((BT : ℝ) + 1) / (κ1 / 2))] with n hn
    rwa [div_le_iff₀ (by positivity)] at hn
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (E2.and (E3.and (E4.and (E5.and
    (E6.and (eventually_ge_atTop (max nT 1)))))))
  refine ⟨N0, fun n hn t ht => ?_⟩
  obtain ⟨e2, e3, e4, e5, e6, e1⟩ := hN0 n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) e1
  have hnT' : nT ≤ n := le_trans (le_max_left _ _) e1
  obtain ⟨hsol, hsimp⟩ := hss n hn1
  obtain ⟨-, -, hdvd, -, -⟩ := hinitω n hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  -- the columns from `(m+1)Δ` on are below `c`
  have hq : ∀ s ∈ Icc (a + σ1) b, ∀ j, m * D.Δ + D.Δ ≤ j → sys.q n ω s j ≤ c := by
    intro s hs j hj
    have hsT : s ∈ Icc 0 D.T := ⟨by linarith [hs.1], hs.2.trans hbT⟩
    have hQ := hsol.2.2.1 s hsT
    have hB := (hnT n hnT' s hsT).1
    by_cases hjB : BT + 1 ≤ j
    · have := antitone_nat_of_succ_le hQ.2.2 hjB
      have := (hQ.2.1 j).1
      linarith
    · push Not at hjB
      have h1 := mul_q_le_total hQ hB (show j ≤ BT by omega)
      have htot : sys.totalMass n ω s = ∑ i ∈ Finset.range (BT + 1), sys.q n ω s (i + 1) := by
        unfold System.totalMass
        refine tsum_eq_sum (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have := antitone_nat_of_succ_le hQ.2.2 (show BT + 1 ≤ i + 1 by omega)
        have := (hQ.2.1 (i + 1)).1
        linarith
      have h2 := e2 s hsT
      rw [Real.dist_eq, abs_lt] at h2
      have h3 := hu_le s hs
      have hjr : r ≤ (j : ℝ) := by
        have : ((m * D.Δ + D.Δ : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
        push_cast at this; rw [hr]; linarith
      have hqj := (hQ.2.1 j).1
      rw [hc, le_div_iff₀ hr0]
      have : sys.q n ω s j * r ≤ sys.q n ω s j * j := mul_le_mul_of_nonneg_left hjr hqj
      rw [← htot] at h1
      linarith
  -- arrivals in `[a + σ₁, a + σ]`
  have hσ1T : a + σ1 ∈ Icc 0 D.T := ⟨by linarith, by linarith⟩
  have hσT : a + σ ∈ Icc 0 D.T := ⟨by linarith, hσb.trans hbT⟩
  have hcount : BT + 1 ≤ sys.arrivals n ω (a + σ) - sys.arrivals n ω (a + σ1) := by
    have f1 := e5 (a + σ) hσT
    have f2 := e5 (a + σ1) hσ1T
    rw [Real.rpow_zero, one_mul, abs_le] at f1 f2
    have hmono := N_mono sys.toPrimitives n ω hσ1T.1 (by linarith) hσT.2
    have key : ((BT : ℝ) + 1) ≤ (sys.arrivals n ω (a + σ) : ℝ) - sys.arrivals n ω (a + σ1) := by
      have h1 : (1 / (n : ℝ)) * ((sys.arrivals n ω (a + σ) : ℝ) - sys.arrivals n ω (a + σ1))
          ≥ κ1 / 2 := by
        rw [mul_sub]; linarith
      have h2 : (n : ℝ) * ((1 / (n : ℝ)) * ((sys.arrivals n ω (a + σ) : ℝ) -
          sys.arrivals n ω (a + σ1))) = (sys.arrivals n ω (a + σ) : ℝ) - sys.arrivals n ω (a + σ1) := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hnpos.le
      rw [h2] at h3; linarith
    have : ((BT + 1 : ℕ) : ℝ) ≤ ((sys.arrivals n ω (a + σ) - sys.arrivals n ω (a + σ1) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hmono]; linarith
    exact_mod_cast this
  have hdesc := desc hn1 hsol hsimp hdvd (L := m * D.Δ) (Dvd.intro_left _ rfl) e3 e4
    (ts := a + σ1) (te := b) hσ1T.1 hbT hq
    (sys.arrivals n ω t - sys.arrivals n ω (a + σ1)) (s := a + σ1) (t := t) le_rfl
    (by linarith [ht.1]) ht.2 le_rfl
  have hmono2 := N_mono sys.toPrimitives n ω hσT.1 ht.1 (ht.2.trans hbT)
  have hℓB := (hnT n hnT' (a + σ1) hσ1T).2
  have hk : BT + 1 ≤ (sys.arrivals n ω t - sys.arrivals n ω (a + σ1)) * D.Δ := by
    have := Nat.le_mul_of_pos_right (sys.arrivals n ω t - sys.arrivals n ω (a + σ1)) D.one_le_Δ
    omega
  have : sys.ℓ n ω (a + σ1) - (sys.arrivals n ω t - sys.arrivals n ω (a + σ1)) * D.Δ = 0 := by
    omega
  rw [this, max_eq_left (Nat.zero_le _)] at hdesc
  exact hdesc

end UnknownLoads.Refined.P10


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P11

open UnknownLoads.Refined UnknownLoads.Refined.Ev UnknownLoads.Refined.P9
  UnknownLoads.Refined.P10

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

/-- `αₙ < 1 − 1/n` eventually, from `κ ≤ n^{γ₀}(1 − αₙ)` with `γ₀ < 1`. -/
lemma alpha_ev (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα_rate : ∃ κ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) ^ γ₀ * (1 - α n)) :
    ∀ᶠ n : ℕ in atTop, α n < 1 - 1 / (n : ℝ) := by
  obtain ⟨κ, hκ, hev⟩ := hα_rate
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - γ₀)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith [hγ₀.2])).comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, h1.eventually_gt_atTop (1 / κ), eventually_ge_atTop 1] with n h2 h3 h4
  have hn : (0 : ℝ) < n := by exact_mod_cast h4
  have hpow : (n : ℝ) = (n : ℝ) ^ γ₀ * (n : ℝ) ^ (1 - γ₀) := by
    rw [← Real.rpow_add hn]; simp
  have hg : 0 < (n : ℝ) ^ γ₀ := Real.rpow_pos_of_pos hn _
  have h3' : 1 < (n : ℝ) ^ (1 - γ₀) * κ := by
    rw [div_lt_iff₀ hκ] at h3; exact h3
  have hκn : (n : ℝ) ^ γ₀ < κ * n := by
    have e : (n : ℝ) ^ γ₀ * ((n : ℝ) ^ (1 - γ₀) * κ) = κ * n := by
      rw [← mul_assoc, ← hpow]; ring
    have := mul_lt_mul_of_pos_left h3' hg
    linarith
  have key : 1 < (1 - α n) * n := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_left hc hg.le
    nlinarith
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hn]
  exact key

/-- (15)/(19): if `ρ ≥ c` on `[s, t] ⊂ [0, T]` then `u(t) ≥ c + (u(s) - c) e^{-µ(t-s)}`. -/
lemma fluid_lower (D : LoadData) (q0 : ℕ → ℝ) {s t c : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ D.T) (hc : ∀ r ∈ Icc s t, c ≤ D.rho r) :
    c + (D.fluidU q0 s - c) * Real.exp (-D.mu * (t - s)) ≤ D.fluidU q0 t := by
  rw [fluid_split D q0 hs hst ht]
  have hmono : (∫ r in s..t, c * D.mu * Real.exp (-D.mu * (t - r))) ≤
      ∫ r in s..t, D.rho r * D.mu * Real.exp (-D.mu * (t - r)) := by
    apply intervalIntegral.integral_mono_on hst
    · apply Continuous.intervalIntegrable; fun_prop
    · exact kernel_intervalIntegrable D hs hst ht
    · intro r hr
      have := hc r hr
      have hp : 0 ≤ D.mu * Real.exp (-D.mu * (t - r)) := by
        have := D.mu_pos; positivity
      nlinarith
  rw [kernel_const_integral] at hmono
  nlinarith

/-- Finite support: the tail mass is a finite sum. -/
lemma tail_eq_sum {q : ℕ → ℝ} {B : ℕ} (hq : q ∈ OccupancySpace) (hB : q (B + 1) = 0) (j : ℕ) :
    (∑' i, q (i + j)) = ∑ i ∈ Finset.range (B + 1), q (i + j) := by
  refine tsum_eq_sum (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have := antitone_nat_of_succ_le hq.2.2 (show B + 1 ≤ i + j by omega)
  have := (hq.2.1 (i + j)).1
  linarith

lemma tailE_eq {q : ℕ → ℝ} {B : ℕ} (hq : q ∈ OccupancySpace) (hB : q (B + 1) = 0) (j : ℕ) :
    (∑' i, ENNReal.ofReal (q (i + j))) = ENNReal.ofReal (∑' i, q (i + j)) := by
  rw [tail_eq_sum hq hB, ENNReal.ofReal_sum_of_nonneg (fun i _ => (hq.2.1 _).1)]
  refine tsum_eq_sum (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  have := antitone_nat_of_succ_le hq.2.2 (show B + 1 ≤ i + j by omega)
  have := (hq.2.1 (i + j)).1
  rw [ENNReal.ofReal_eq_zero]; linarith

lemma tail_le_total {q : ℕ → ℝ} {B : ℕ} (hq : q ∈ OccupancySpace) (hB : q (B + 1) = 0)
    (j : ℕ) : (∑' i, q (i + (j + 1))) ≤ ∑' i, q (i + 1) := by
  rw [tail_eq_sum hq hB, tail_eq_sum hq hB]
  exact Finset.sum_le_sum (fun i _ => antitone_nat_of_succ_le hq.2.2 (by omega))

theorem cor11 (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα_lim : Tendsto α atTop (𝓝 1))
    (hα_rate : ∃ κ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) ^ γ₀ * (1 - α n))
    (m : ℕ) (a b : ℝ) (hbd : D.IsBounded sys.q0 m a b)
    (σ : ℝ) (hσ : D.sigmaBd sys.q0 a b m < σ)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω) :
    Filter.limsup (fun n : ℕ => ⨆ t ∈ Icc (a + σ) b,
        sys.tailMassE n ω t ((m + 1) * D.Δ + 1) *
          ENNReal.ofReal (Real.exp (D.mu * (t - (a + σ))))) atTop ≤
      ENNReal.ofReal (D.fluidU sys.q0 (a + σ)) := by
  have hω' := hω
  obtain ⟨-, hss, -, -, hQ, ⟨nT, hnT⟩, hq0lim, -, -⟩ := hω'
  have hbd' := hbd
  obtain ⟨ha0, hab, hbT, hmρ, -, -⟩ := hbd'
  have hμ := D.mu_pos
  set t0 := a + σ with ht0
  set r : ℕ := (m + 1) * D.Δ with hr
  have hsB0 : 0 ≤ D.sigmaBd sys.q0 a b m := by
    simp only [LoadData.sigmaBd]; split_ifs
    · exact mul_nonneg (by positivity) (le_max_right _ _)
    · exact le_rfl
  have hσpos : 0 < σ := lt_of_le_of_lt hsB0 hσ
  have hocc : ∀ n : ℕ, 1 ≤ n → ∀ t ∈ Icc 0 D.T, sys.q n ω t ∈ OccupancySpace :=
    fun n hn t ht => (hss n hn).1.2.2.1 t ht
  have hIT : ∀ t ∈ Icc t0 b, t ∈ Icc 0 D.T := fun t ht => ⟨by linarith [ht.1], ht.2.trans hbT⟩
  -- the real-valued statement
  have key : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc t0 b,
      sys.tailMass n ω t (r + 1) * Real.exp (D.mu * (t - t0)) ≤ D.fluidU sys.q0 t0 + ε := by
    intro ε hε
    by_cases hlt : t0 < b
    · by_contra hcon
      rw [not_eventually] at hcon
      obtain ⟨nbd, hnbd⟩ := prop10 D sys γ₀ hγ₀ hα_lim hα_rate m a b hbd σ hσ BT ω hω
      obtain ⟨c, -, hc1, Nc, hNc⟩ := col_bound D sys m a b hbd σ hσ BT ω hω
      obtain ⟨φ0, hφ0, hP⟩ := extraction_of_frequently_atTop
        (hcon.and_eventually ((eventually_ge_atTop (max (max nbd Nc) (max nT 1))).and
          (alpha_ev γ₀ hγ₀ hα_rate)))
      obtain ⟨ψ, hψ, y, hy⟩ := hQ.1 φ0 hφ0
      set φ := φ0 ∘ ψ with hφ_def
      have hφ : StrictMono φ := hφ0.comp hψ
      have hφN : ∀ k, max (max nbd Nc) (max nT 1) ≤ φ k := fun k => (hP (ψ k)).2.1
      have hαφ : ∀ k, α (φ k) < 1 - 1 / (φ k : ℝ) := fun k => (hP (ψ k)).2.2
      have hφ1 : ∀ k, 1 ≤ φ k := fun k => le_trans (by omega) (hφN k)
      have hb : ∀ t ∈ Icc t0 b, ∀ k, sys.ℓ (φ k) ω t ≤ r ∧ sys.q (φ k) ω t r < 1 := by
        intro t ht k
        refine ⟨(hnbd (φ k) (le_trans (by omega) (hφN k)) t ht).trans ?_, ?_⟩
        · rw [hr]; exact Nat.mul_le_mul_right _ (by omega)
        · exact lt_of_le_of_lt (hNc (φ k) (le_trans (by omega) (hφN k)) t ht r
            (by rw [hr, Nat.succ_mul])) hc1
      -- `u(t₀) > 0`
      have hq0nn : ∀ i, 0 ≤ sys.q0 i := by
        intro i
        apply ge_of_tendsto (hq0lim i)
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact ((hocc n hn 0 ⟨le_rfl, D.T_pos.le⟩).2.1 i).1
      have hρnn : ∀ x ∈ Icc 0 D.T, 0 ≤ D.rho x := fun x hx =>
        div_nonneg (D.lam_nonneg x hx) hμ.le
      have hua : 0 ≤ D.fluidU sys.q0 a := by
        have h := fluid_lower D sys.q0 (s := 0) (t := a) (c := 0) le_rfl ha0 (hab.trans hbT)
          (fun x hx => hρnn x ⟨hx.1, hx.2.trans (hab.trans hbT)⟩)
        have h0 : D.fluidU sys.q0 0 = ∑' i, sys.q0 (i + 1) := by
          simp [LoadData.fluidU]
        have : 0 ≤ D.fluidU sys.q0 0 := h0 ▸ tsum_nonneg (fun i => hq0nn (i + 1))
        have := Real.exp_pos (-D.mu * (a - 0))
        nlinarith
      have hρbdd' : BddBelow (D.rho '' Icc a b) := ⟨0, by
        rintro _ ⟨x, hx, rfl⟩
        exact hρnn x ⟨ha0.trans hx.1, hx.2.trans hbT⟩⟩
      have hρge : ∀ x ∈ Icc a b, D.rhoMin a b ≤ D.rho x := fun x hx =>
        csInf_le hρbdd' (mem_image_of_mem _ hx)
      have hρmin0 : 0 < D.rhoMin a b := lt_of_le_of_lt (by positivity) hmρ
      have hu : 0 < D.fluidU sys.q0 t0 := by
        have h := fluid_lower D sys.q0 (s := a) (t := t0) (c := D.rhoMin a b) ha0
          (by linarith) (hlt.le.trans hbT) (fun x hx => hρge x ⟨hx.1, hx.2.trans hlt.le⟩)
        have he : Real.exp (-D.mu * (t0 - a)) < 1 := by
          rw [← Real.exp_zero]; apply Real.exp_lt_exp.mpr; rw [ht0]; nlinarith
        have he0 := Real.exp_pos (-D.mu * (t0 - a))
        nlinarith
      obtain ⟨-, v, hv, hvlt⟩ := prop9a D sys BT ω hω φ hφ (hφ1 0) hαφ y (fun i => hy i) r
        ⟨m + 1, by omega, rfl⟩ t0 b (by linarith) hlt hbT hb hu
      set ε' := ε * Real.exp (-D.mu * D.T) with hε'
      have hε'pos : 0 < ε' := mul_pos hε (Real.exp_pos _)
      obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hv ε' hε'pos).exists
      have hPk := (hP (ψ k)).1
      apply hPk
      intro t ht
      have h1 := hk t (hIT t ht)
      rw [Real.dist_eq, abs_lt] at h1
      have h2 := hvlt t ht
      have hE := Real.exp_pos (D.mu * (t - t0))
      have hEE : Real.exp (-D.mu * (t - t0)) * Real.exp (D.mu * (t - t0)) = 1 := by
        rw [← Real.exp_add]; simp
      have hET : ε' * Real.exp (D.mu * (t - t0)) ≤ ε := by
        rw [hε', mul_assoc, ← Real.exp_add]
        have : -D.mu * D.T + D.mu * (t - t0) ≤ 0 := by
          have : t - t0 ≤ D.T := by linarith [ht.2, hbT, ht.1]
          nlinarith
        calc ε * Real.exp (-D.mu * D.T + D.mu * (t - t0)) ≤ ε * 1 :=
              mul_le_mul_of_nonneg_left (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr this)
                hε.le
          _ = ε := mul_one ε
      have h3 : v t * Real.exp (D.mu * (t - t0)) < D.fluidU sys.q0 t0 := by
        have := mul_lt_mul_of_pos_right h2 hE
        rw [mul_assoc, hEE, mul_one] at this; exact this
      show sys.tailMass (φ0 (ψ k)) ω t (r + 1) * Real.exp (D.mu * (t - t0)) ≤ _
      have h4 : sys.tailMass (φ0 (ψ k)) ω t (r + 1) ≤ v t + ε' := by
        have : sys.tailMass (φ k) ω t (r + 1) = sys.tailMass (φ0 (ψ k)) ω t (r + 1) := rfl
        linarith [h1.1]
      have h5 := mul_le_mul_of_nonneg_right h4 hE.le
      nlinarith
    · push Not at hlt
      have E2 := Metric.tendstoUniformlyOn_iff.mp (proposition_8 D sys BT ω hω) ε hε
      filter_upwards [E2, eventually_ge_atTop (max nT 1)] with n hn hn1 t ht
      have htt : t = t0 := le_antisymm (ht.2.trans hlt) ht.1
      have htT := hIT t ht
      have h1 := hn t htT
      rw [Real.dist_eq, abs_lt] at h1
      have hq := hocc n (le_trans (le_max_right _ _) hn1) t htT
      have hB := (hnT n (le_trans (le_max_left _ _) hn1) t htT).1
      have h2 := tail_le_total hq hB r
      rw [htt, sub_self, mul_zero, Real.exp_zero, mul_one]
      rw [htt] at h1 h2
      unfold System.tailMass
      unfold System.totalMass at h1
      linarith [h1.2]
  -- back to `ℝ≥0∞`
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [key ε (by exact_mod_cast hε), eventually_ge_atTop (max nT 1)] with n hn hn1
  apply iSup₂_le
  intro t ht
  have htT := hIT t ht
  have hq := hocc n (le_trans (le_max_right _ _) hn1) t htT
  have hB := (hnT n (le_trans (le_max_left _ _) hn1) t htT).1
  have hE : System.tailMassE sys n ω t (r + 1) = ENNReal.ofReal (sys.tailMass n ω t (r + 1)) := by
    unfold System.tailMassE System.tailMass
    exact tailE_eq hq hB _
  have hnn : 0 ≤ sys.tailMass n ω t (r + 1) := by
    unfold System.tailMass; exact tsum_nonneg (fun i => (hq.2.1 _).1)
  rw [hE, ← ENNReal.ofReal_mul hnn]
  calc ENNReal.ofReal (sys.tailMass n ω t (r + 1) * Real.exp (D.mu * (t - t0)))
      ≤ ENNReal.ofReal (D.fluidU sys.q0 t0 + ε) := ENNReal.ofReal_le_ofReal (hn t ht)
    _ ≤ ENNReal.ofReal (D.fluidU sys.q0 t0) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (D.fluidU sys.q0 t0) + ε := by rw [ENNReal.ofReal_coe_nnreal]

end UnknownLoads.Refined.P11


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Interval

namespace UnknownLoads.Refined.P13

open UnknownLoads.Refined UnknownLoads.Refined.Ev UnknownLoads.Refined.P9
  UnknownLoads.Refined.P10 UnknownLoads.Refined.P11

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
variable {sys : System D Ω P α} {n : ℕ} {ω : Ω}

lemma Icc_succ_eq_Ioc (a b : ℕ) : Finset.Icc (a + 1) b = Finset.Ioc a b := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

/-- Each coordinate of the occupancy jumps down by at most `1/n`. -/
lemma jump_lower (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {τ : ℝ} (hτ : τ ∈ Ioc 0 D.T) (i : ℕ) :
    Primitives.qLeft (sys.q n ω) τ i - 1 / (n : ℝ) ≤ sys.q n ω τ i := by
  obtain ⟨s0, hs0, h0⟩ := left_const hsol hτ i
  obtain ⟨hN, hDc, hq, -, -⟩ := h0 s0 ⟨le_rfl, hs0.2⟩
  have hs0T : s0 ∈ Icc 0 D.T := ⟨hs0.1, hs0.2.le.trans hτ.2⟩
  have hτT : τ ∈ Icc 0 D.T := ⟨hτ.1.le, hτ.2⟩
  have e1 := hsol.2.2.2.1 τ hτT i
  have e0 := hsol.2.2.2.1 s0 hs0T i
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  -- arrivals only add
  have hA : sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) s0 i ≤
      sys.arrivalProc n ω (sys.q n ω) (sys.ℓ n ω) τ i := by
    unfold Primitives.arrivalProc
    split_ifs
    · exact le_rfl
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (N_mono sys.toPrimitives n ω hs0.1 hs0.2.le hτ.2)⟩
      · intro k _ _; exact route_nonneg _ _ _ _ _
  -- departures jump by at most `1/n`
  have hD : sys.departureProc n ω (sys.q n ω) τ i - sys.departureProc n ω (sys.q n ω) s0 i ≤
      1 / (n : ℝ) := by
    have hj := ((hsimp τ hτ).2.1 i)
    unfold jumpAt at hj
    have hL : Function.leftLim (fun s => (n : ℝ) * sys.dep n ω s i) τ =
        (n : ℝ) * sys.dep n ω s0 i := by
      apply leftLim_eq_of_tendsto
      refine tendsto_const_nhds.congr' (eventually_of_mem (Ico_mem_nhdsLT hs0.2) ?_)
      intro s hs
      simp only
      rw [dep_eq, dep_eq, (h0 s hs).2.1]
    rw [hL] at hj
    unfold System.dep at hj
    have : (n : ℝ) * (sys.departureProc n ω (sys.q n ω) τ i -
        sys.departureProc n ω (sys.q n ω) s0 i) ≤ (n : ℝ) * (1 / (n : ℝ)) := by
      rw [mul_one_div_cancel hnpos.ne']; linarith
    exact le_of_mul_le_mul_left this hnpos
  rw [← hq]
  linarith

/-- Remark 2 sets in once more than `B_T` arrivals have occurred (while `ℓₙ ≤ B_T`). -/
lemma inv_after (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hα : α n < 1 - 1 / (n : ℝ))
    (hinit : ∀ i, ∃ k : ℕ, (n : ℝ) * sys.qInit n ω i = k) {BT : ℕ}
    (hB : ∀ t ∈ Icc 0 D.T, sys.ℓ n ω t ≤ BT) {ts : ℝ} (hts : ts ∈ Icc 0 D.T)
    (hN : BT + 1 ≤ sys.arrivals n ω ts) :
    ∀ t ∈ Icc ts D.T, sys.q n ω t (sys.ℓ n ω t + D.Δ) < 1 := by
  set K := sys.arrivals n ω ts with hK
  have hTT : D.T ∈ Icc 0 D.T := ⟨D.T_pos.le, le_rfl⟩
  obtain ⟨c1, c2, c3⟩ := jt_props hn hsol hsimp (by omega : 1 ≤ K) hts le_rfl
  set τ := sys.jumpTime n ω K with hτ
  have hKT : K ≤ sys.arrivals n ω D.T := N_mono sys.toPrimitives n ω hts.1 hts.2 le_rfl
  have hτI : τ ∈ Ioc 0 D.T := ⟨c1.1, c1.2.trans hts.2⟩
  have harr : ∀ s ∈ Ico 0 τ, sys.arrivals n ω s < sys.arrivals n ω τ := by
    intro s hs; rw [c2]; exact c3 s hs
  by_cases hmis : Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ + D.Δ) = 1
  · have h1 : K * D.Δ ≤ sys.ℓ n ω τ := mis_ell hn hsol hsimp hα hinit K (by omega) hKT hmis
    have h2 := hB τ ⟨c1.1.le, hτI.2⟩
    have h3 : K ≤ K * D.Δ := Nat.le_mul_of_pos_right K D.one_le_Δ
    omega
  · have hQ := qLeft_mem hsol hτI
    have hlt := lt_of_le_of_ne ((hQ.2.1 _).2) hmis
    have hstep := r2_step hn hsol hsimp hα hinit hτI harr hlt
    intro t ht
    exact r2 hn hsol hsimp hα hinit _ c1.1.le (c1.2.trans ht.1) ht.2 le_rfl hstep

/-- Below `j` with Remark 2's invariant, a task is routed to a column `≤ j`. -/
lemma route_sum_j (Δ : ℕ) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {q : ℕ → ℝ}
    (hq : q ∈ OccupancySpace) {B ℓ j : ℕ} (hB : q (B + 1) = 0) (hℓj : ℓ ≤ j) (hdl : Δ ∣ ℓ)
    (hdj : Δ ∣ j) (hqj : q j < 1) (hh : q (ℓ + Δ) ≠ 1) :
    ∑ i ∈ Finset.Icc 1 j, route Δ u q ℓ i = 1 := by
  set M := B + 1 + j + Δ with hM
  have h := route_sum_eq_one Δ u hu q hq ℓ (B + 1) M hB (by omega) (by omega)
  rw [show (1 : ℕ) = 0 + 1 from rfl, Icc_succ_eq_Ioc] at h ⊢
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le j) (show j ≤ M by omega)] at h
  have hz : ∑ i ∈ Finset.Ioc j M, route Δ u q ℓ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_Ioc] at hi
    exact route_zero_above Δ u q hℓj hdl hdj hqj hh hi.1
  linarith

/-- On `[τ₁, t]` with `ℓₙ ≤ j`, `qₙ(j) < 1` after `τ₁` and Remark 2's invariant, every arrival
goes to a column `≤ j`: `∑_{i ≤ j} [𝒜ₙ(t,i) − 𝒜ₙ(τ₁,i)] = (𝒩(t) − 𝒩(τ₁))/n`. -/
lemma arr_sum_j (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hdvd : D.Δ ∣ sys.ℓInit n ω) {j : ℕ} (hdj : D.Δ ∣ j)
    {B : ℕ} (hB : ∀ s ∈ Icc 0 D.T, sys.q n ω s (B + 1) = 0) {τ1 t : ℝ} (hτ1 : 0 ≤ τ1)
    (hτt : τ1 ≤ t) (ht : t ≤ D.T) (hℓ : ∀ s ∈ Icc τ1 t, sys.ℓ n ω s ≤ j)
    (hqj : ∀ s ∈ Ioc τ1 t, sys.q n ω s j < 1)
    (hinv : ∀ s ∈ Icc τ1 t, sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1) :
    ∑ i ∈ Finset.Icc 1 j, (sys.arr n ω t i - sys.arr n ω τ1 i) =
      (1 / (n : ℝ)) * ((sys.arrivals n ω t : ℝ) - sys.arrivals n ω τ1) := by
  have htT : t ∈ Icc 0 D.T := ⟨hτ1.trans hτt, ht⟩
  set m := sys.arrivals n ω τ1 with hm
  set M := sys.arrivals n ω t with hM
  have hmM : m ≤ M := N_mono sys.toPrimitives n ω hτ1 hτt ht
  set r : ℕ → ℕ → ℝ := fun k i => route D.Δ (sys.U k ω)
    (Primitives.qLeft (sys.q n ω) (sys.jumpTime n ω k))
    (Function.leftLim (sys.ℓ n ω) (sys.jumpTime n ω k)) i with hr
  have hsplit : ∀ i ∈ Finset.Icc 1 j, sys.arr n ω t i - sys.arr n ω τ1 i =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Ioc m M, r k i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi0 : i ≠ 0 := by omega
    unfold System.arr Primitives.arrivalProc
    simp only [hi0, if_false]
    rw [← hm, ← hM, show (1 : ℕ) = 0 + 1 from rfl, Icc_succ_eq_Ioc, Icc_succ_eq_Ioc]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le m) hmM]
    simp only [hr]
    ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_comm]
  have hone : ∀ k ∈ Finset.Ioc m M, ∑ i ∈ Finset.Icc 1 j, r k i = 1 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    obtain ⟨c1, c2, c3⟩ := jt_props hn hsol hsimp (by omega : 1 ≤ k) htT hk.2
    set τ := sys.jumpTime n ω k with hτ
    have hτ1lt : τ1 < τ := by
      by_contra h; push Not at h
      have := N_mono sys.toPrimitives n ω c1.1.le h (hτt.trans ht)
      omega
    have hτI : τ ∈ Ioc 0 D.T := ⟨c1.1, c1.2.trans ht⟩
    set l' := Function.leftLim (sys.ℓ n ω) τ with hl'
    obtain ⟨s1, hs1, h1⟩ := left_const hsol hτI j
    obtain ⟨s2, hs2, h2⟩ := left_const hsol hτI (l' + D.Δ)
    obtain ⟨s3, hs3, h3⟩ := left_const hsol hτI (B + 1)
    set s := max (max s1 s2) (max s3 ((τ1 + τ) / 2)) with hs
    have hsτ : s < τ := max_lt (max_lt hs1.2 hs2.2) (max_lt hs3.2 (by linarith))
    have hsI1 : s ∈ Ico s1 τ := ⟨(le_max_left _ _).trans (le_max_left _ _), hsτ⟩
    have hsI2 : s ∈ Ico s2 τ := ⟨(le_max_right _ _).trans (le_max_left _ _), hsτ⟩
    have hsI3 : s ∈ Ico s3 τ := ⟨(le_max_left _ _).trans (le_max_right _ _), hsτ⟩
    have hsgt : τ1 < s := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    have hsIoc : s ∈ Ioc τ1 t := ⟨hsgt, hsτ.le.trans c1.2⟩
    have hsT : s ∈ Icc 0 D.T := ⟨hτ1.trans hsgt.le, hsIoc.2.trans ht⟩
    have eqj : sys.q n ω s j = Primitives.qLeft (sys.q n ω) τ j := (h1 s hsI1).2.2.1
    have eqℓ : sys.ℓ n ω s = l' := (h1 s hsI1).2.2.2.1
    have eqh : sys.q n ω s (l' + D.Δ) = Primitives.qLeft (sys.q n ω) τ (l' + D.Δ) :=
      (h2 s hsI2).2.2.1
    have eqB : sys.q n ω s (B + 1) = Primitives.qLeft (sys.q n ω) τ (B + 1) := (h3 s hsI3).2.2.1
    have hQ := qLeft_mem hsol hτI
    have hℓs := hℓ s ⟨hsgt.le, hsIoc.2⟩
    have hinvs := hinv s ⟨hsgt.le, hsIoc.2⟩
    rw [eqℓ] at hℓs hinvs
    have hdl : D.Δ ∣ l' := eqℓ ▸ ell_dvd hsol hdvd hsT
    simp only [hr]
    exact route_sum_j D.Δ (sys.U_mem k ω) hQ (by rw [← eqB]; exact hB s hsT) hℓs hdl hdj
      (by rw [← eqj]; exact hqj s hsIoc) (by rw [← eqh]; exact hinvs.ne)
  rw [Finset.sum_congr rfl hone, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
  push_cast [Nat.cast_sub hmM]
  ring

/-- `∑_{i=1}^j i [q(i) − q(i+1)] = ∑_{i=1}^j q(i) − j q(j+1)`. -/
lemma abel_j (q : ℕ → ℝ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, (i : ℝ) * (q i - q (i + 1)) =
      ∑ i ∈ Finset.Icc 1 j, q i - j * q (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

/-- Lemma 12 (with Remark 2's invariant and `λ ≥ µ j`): the mass in the first `j` columns does
not drop by more than `2 sup |δₙ(j)|`. -/
lemma mass_ineq (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hdvd : D.Δ ∣ sys.ℓInit n ω) {j : ℕ} (hdj : D.Δ ∣ j)
    {B : ℕ} (hB : ∀ s ∈ Icc 0 D.T, sys.q n ω s (B + 1) = 0) {τ1 t : ℝ} (hτ1 : 0 ≤ τ1)
    (hτt : τ1 ≤ t) (ht : t ≤ D.T) (hℓ : ∀ s ∈ Icc τ1 t, sys.ℓ n ω s ≤ j)
    (hqj : ∀ s ∈ Ioc τ1 t, sys.q n ω s j < 1)
    (hinv : ∀ s ∈ Icc τ1 t, sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1)
    (hlam : ∀ s ∈ Icc τ1 t, D.mu * j ≤ D.lam s) {Mδ : ℝ}
    (hδ : ∀ s ∈ Icc 0 D.T, |sys.delta n ω s j| ≤ Mδ) :
    ∑ i ∈ Finset.Icc 1 j, sys.q n ω τ1 i - 2 * Mδ ≤ ∑ i ∈ Finset.Icc 1 j, sys.q n ω t i := by
  have htT : t ∈ Icc 0 D.T := ⟨hτ1.trans hτt, ht⟩
  have hτT : τ1 ∈ Icc 0 D.T := ⟨hτ1, hτt.trans ht⟩
  have hA := arr_sum_j hn hsol hsimp hdvd hdj hB hτ1 hτt ht hℓ hqj hinv
  set g : ℕ → ℝ → ℝ := fun i s => D.mu * i * (sys.q n ω s i - sys.q n ω s (i + 1)) with hg
  have hgint : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ D.T → IntervalIntegrable (g i) volume a b := by
    intro i a b ha hab hb
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 := (q_int hsol i).mono_set (Icc_subset_Icc ha hb)
    have h2 := (q_int hsol (i + 1)).mono_set (Icc_subset_Icc ha hb)
    exact (h1.sub h2).const_mul _
  -- the equations, summed over `i ≤ j`
  have hS : ∑ i ∈ Finset.Icc 1 j, sys.q n ω t i - ∑ i ∈ Finset.Icc 1 j, sys.q n ω τ1 i =
      ∑ i ∈ Finset.Icc 1 j, (sys.arr n ω t i - sys.arr n ω τ1 i) -
        ∑ i ∈ Finset.Icc 1 j, (sys.dep n ω t i - sys.dep n ω τ1 i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e1 := hsol.2.2.2.1 t htT i
    have e0 := hsol.2.2.2.1 τ1 hτT i
    unfold System.arr System.dep
    linarith
  -- the integrals
  have hI : ∑ i ∈ Finset.Icc 1 j, ((∫ s in (0 : ℝ)..t, g i s) - ∫ s in (0 : ℝ)..τ1, g i s) ≤
      D.mu * j * (t - τ1) := by
    have e : ∀ i ∈ Finset.Icc 1 j, ((∫ s in (0 : ℝ)..t, g i s) - ∫ s in (0 : ℝ)..τ1, g i s) =
        ∫ s in τ1..t, g i s := fun i _ =>
      intervalIntegral.integral_interval_sub_left (hgint i 0 t le_rfl htT.1 ht)
        (hgint i 0 τ1 le_rfl hτ1 hτT.2)
    rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finsetSum
      (fun i _ => hgint i τ1 t hτ1 hτt ht)]
    have hle : ∀ s ∈ Icc τ1 t, ∑ i ∈ Finset.Icc 1 j, g i s ≤ D.mu * j := by
      intro s hs
      have hsT : s ∈ Icc 0 D.T := ⟨hτ1.trans hs.1, hs.2.trans ht⟩
      have hQ := hsol.2.2.1 s hsT
      have e2 : ∑ i ∈ Finset.Icc 1 j, g i s =
          D.mu * ∑ i ∈ Finset.Icc 1 j, (i : ℝ) * (sys.q n ω s i - sys.q n ω s (i + 1)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; simp only [hg]; ring
      rw [e2, abel_j]
      have h1 : ∑ i ∈ Finset.Icc 1 j, sys.q n ω s i ≤ j := by
        calc ∑ i ∈ Finset.Icc 1 j, sys.q n ω s i ≤ ∑ _i ∈ Finset.Icc 1 j, (1 : ℝ) :=
              Finset.sum_le_sum (fun i _ => (hQ.2.1 i).2)
          _ = j := by simp
      have h2 : 0 ≤ (j : ℝ) * sys.q n ω s (j + 1) := mul_nonneg j.cast_nonneg (hQ.2.1 _).1
      have := D.mu_pos
      nlinarith
    have := intervalIntegral.integral_mono_on hτt
      (by
        have h := IntervalIntegrable.sum (Finset.Icc 1 j) (fun i _ => hgint i τ1 t hτ1 hτt ht)
        rw [Finset.sum_fn] at h; exact h)
      (intervalIntegrable_const (c := D.mu * j)) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have hcum : D.mu * j * (t - τ1) ≤ D.cumRate t - D.cumRate τ1 := by
    rw [cumRate_sub D hτ1 hτt ht]
    have := intervalIntegral.integral_mono_on hτt (intervalIntegrable_const (c := D.mu * j))
      (lam_int D hτ1 hτt ht) hlam
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  -- `δ`
  have hδt := hδ t htT
  have hδ0 := hδ τ1 hτT
  rw [abs_le] at hδt hδ0
  unfold System.delta at hδt hδ0
  have hD : ∑ i ∈ Finset.Icc 1 j, (sys.dep n ω t i - sys.dep n ω τ1 i) =
      ∑ i ∈ Finset.Icc 1 j, (sys.dep n ω t i - ∫ s in (0 : ℝ)..t, g i s) -
        ∑ i ∈ Finset.Icc 1 j, (sys.dep n ω τ1 i - ∫ s in (0 : ℝ)..τ1, g i s) +
        ∑ i ∈ Finset.Icc 1 j, ((∫ s in (0 : ℝ)..t, g i s) - ∫ s in (0 : ℝ)..τ1, g i s) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  simp only [hg] at hD hI
  rw [hA] at hS
  have : (1 / (n : ℝ)) * ((sys.arrivals n ω t : ℝ) - sys.arrivals n ω τ1) =
      (1 / (n : ℝ)) * (sys.arrivals n ω t : ℝ) - (1 / (n : ℝ)) * (sys.arrivals n ω τ1 : ℝ) := by
    ring
  linarith

/-- From the last time `qₙ(j) = 1`: `qₙ(t, j) ≥ 1 − (2 sup |δₙ(j)| + j/n)`. -/
lemma mass_lower (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) (hdvd : D.Δ ∣ sys.ℓInit n ω) {j : ℕ} (hdj : D.Δ ∣ j)
    (hj1 : 1 ≤ j) {B : ℕ} (hB : ∀ s ∈ Icc 0 D.T, sys.q n ω s (B + 1) = 0) {ζ t : ℝ}
    (hζ : 0 ≤ ζ) (hζt : ζ ≤ t) (ht : t ≤ D.T) (hq1 : sys.q n ω ζ j = 1)
    (hℓ : ∀ s ∈ Icc ζ t, sys.ℓ n ω s ≤ j)
    (hinv : ∀ s ∈ Icc ζ t, sys.q n ω s (sys.ℓ n ω s + D.Δ) < 1)
    (hlam : ∀ s ∈ Icc ζ t, D.mu * j ≤ D.lam s) {Mδ : ℝ}
    (hδ : ∀ s ∈ Icc 0 D.T, |sys.delta n ω s j| ≤ Mδ) :
    1 - (2 * Mδ + (j : ℝ) / n) ≤ sys.q n ω t j := by
  set A := {s : ℝ | s ∈ Icc ζ t ∧ sys.q n ω s j = 1} with hA
  have hζA : ζ ∈ A := ⟨⟨le_rfl, hζt⟩, hq1⟩
  have hbdd : BddAbove A := ⟨t, fun s hs => hs.1.2⟩
  set τ1 := sSup A with hτ1
  have hζτ : ζ ≤ τ1 := le_csSup hbdd hζA
  have hτt : τ1 ≤ t := csSup_le ⟨ζ, hζA⟩ (fun s hs => hs.1.2)
  have hτT : τ1 ∈ Icc 0 D.T := ⟨hζ.trans hζτ, hτt.trans ht⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  -- after `τ₁`, `q(j) < 1`
  have hlt : ∀ s ∈ Ioc τ1 t, sys.q n ω s j < 1 := by
    intro s hs
    have hsT : s ∈ Icc 0 D.T := ⟨hτT.1.trans hs.1.le, hs.2.trans ht⟩
    have hle := ((hsol.2.2.1 s hsT).2.1 j).2
    refine lt_of_le_of_ne hle (fun heq => ?_)
    have := le_csSup hbdd ⟨⟨hζτ.trans hs.1.le, hs.2⟩, heq⟩
    linarith [hs.1]
  -- the mass at `τ₁`
  have hSτ : (j : ℝ) - (j : ℝ) / n ≤ ∑ i ∈ Finset.Icc 1 j, sys.q n ω τ1 i := by
    have hall : ∀ i ∈ Finset.Icc 1 j, 1 - 1 / (n : ℝ) ≤ sys.q n ω τ1 i := by
      by_cases hτq : sys.q n ω τ1 j = 1
      · intro i hi
        rw [Finset.mem_Icc] at hi
        have hQ := hsol.2.2.1 τ1 hτT
        have := antitone_nat_of_succ_le hQ.2.2 hi.2
        have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
        linarith
      · have hτζ : ζ < τ1 := by
          rcases eq_or_lt_of_le hζτ with h | h
          · rw [← h] at hτq; exact absurd hq1 hτq
          · exact h
        have hτI : τ1 ∈ Ioc 0 D.T := ⟨hζ.trans_lt hτζ, hτT.2⟩
        obtain ⟨s0, hs0, h0⟩ := left_const hsol hτI j
        obtain ⟨s, hsA, hs⟩ := exists_lt_of_lt_csSup ⟨ζ, hζA⟩ (max_lt hs0.2 hτζ)
        have hsτ : s ≤ τ1 := le_csSup hbdd hsA
        have hsτ' : s < τ1 := lt_of_le_of_ne hsτ (fun h => by rw [h] at hsA; exact hτq hsA.2)
        have hqL : Primitives.qLeft (sys.q n ω) τ1 j = 1 := by
          rw [← (h0 s ⟨(le_max_left _ _).trans hs.le, hsτ'⟩).2.2.1]; exact hsA.2
        have hQL := qLeft_mem hsol hτI
        intro i hi
        rw [Finset.mem_Icc] at hi
        have h1 := antitone_nat_of_succ_le hQL.2.2 hi.2
        have h2 := (hQL.2.1 i).2
        have h3 := jump_lower hn hsol hsimp hτI i
        rw [hqL] at h1
        linarith
    calc (j : ℝ) - (j : ℝ) / n = ∑ _i ∈ Finset.Icc 1 j, (1 - 1 / (n : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ i ∈ Finset.Icc 1 j, sys.q n ω τ1 i := Finset.sum_le_sum hall
  -- Lemma 12 on `[τ₁, t]`
  have hmass := mass_ineq hn hsol hsimp hdvd hdj hB hτT.1 hτt ht
    (fun s hs => hℓ s ⟨hζτ.trans hs.1, hs.2⟩) hlt
    (fun s hs => hinv s ⟨hζτ.trans hs.1, hs.2⟩)
    (fun s hs => hlam s ⟨hζτ.trans hs.1, hs.2⟩) hδ
  -- `∑_{i ≤ j} q(t, i) ≤ (j − 1) + q(t, j)`
  have htT : t ∈ Icc 0 D.T := ⟨hζ.trans hζt, ht⟩
  have hQt := hsol.2.2.1 t htT
  have hsplit : ∑ i ∈ Finset.Icc 1 j, sys.q n ω t i ≤ ((j : ℝ) - 1) + sys.q n ω t j := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : ∑ i ∈ Finset.Icc 1 j', sys.q n ω t i ≤ j' := by
      calc ∑ i ∈ Finset.Icc 1 j', sys.q n ω t i ≤ ∑ _i ∈ Finset.Icc 1 j', (1 : ℝ) :=
            Finset.sum_le_sum (fun i _ => (hQt.2.1 i).2)
        _ = j' := by simp
    push_cast; linarith
  linarith

/-- The threshold stays at `j` while `qₙ(j) > αₙ` and `ℓₙ ≤ j`. -/
lemma ell_stays (hn : 1 ≤ n) (hsol : sys.Solves (α n) n ω (sys.q n ω) (sys.ℓ n ω))
    (hsimp : sys.SimpleEvents n ω) {j : ℕ} {ζ1 ζ2 : ℝ} (hζ1 : 0 ≤ ζ1) (hζ2 : ζ2 ≤ D.T)
    (hℓ : ∀ s ∈ Icc ζ1 ζ2, sys.ℓ n ω s ≤ j) (hq : ∀ s ∈ Icc ζ1 ζ2, α n < sys.q n ω s j) :
    ∀ (d : ℕ) {s t : ℝ}, ζ1 ≤ s → s ≤ t → t ≤ ζ2 → sys.ℓ n ω s = j →
      sys.arrivals n ω t - sys.arrivals n ω s ≤ d → sys.ℓ n ω t = j := by
  intro d
  induction d with
  | zero =>
    intro s t hs hst ht hℓs hd
    have hmono := N_mono sys.toPrimitives n ω (hζ1.trans hs) hst (ht.trans hζ2)
    have heq : sys.arrivals n ω s = sys.arrivals n ω t := by omega
    rw [(no_arrival hsol (hζ1.trans hs) hst (ht.trans hζ2) heq).1, hℓs]
  | succ d ih =>
    intro s t hs hst ht hℓs hd
    by_cases heq : sys.arrivals n ω s = sys.arrivals n ω t
    · rw [(no_arrival hsol (hζ1.trans hs) hst (ht.trans hζ2) heq).1, hℓs]
    · have hmono := N_mono sys.toPrimitives n ω (hζ1.trans hs) hst (ht.trans hζ2)
      have hlt : sys.arrivals n ω s < sys.arrivals n ω t := lt_of_le_of_ne hmono heq
      obtain ⟨τ, hτ, hNτ, harr, hconst⟩ :=
        next_arrival (hζ1.trans hs) hst (ht.trans hζ2) hlt
      have hτT : τ ∈ Ioc 0 D.T := ⟨(hζ1.trans hs).trans_lt hτ.1, hτ.2.trans (ht.trans hζ2)⟩
      obtain ⟨s0, hs0, h0⟩ := left_const hsol hτT j
      set s' := max s0 s with hs'
      have hs'1 : s' ∈ Ico s0 τ := ⟨le_max_left _ _, max_lt hs0.2 hτ.1⟩
      have hs'2 : s' ∈ Ico s τ := ⟨le_max_right _ _, max_lt hs0.2 hτ.1⟩
      have eqq : sys.q n ω s' j = Primitives.qLeft (sys.q n ω) τ j := (h0 s' hs'1).2.2.1
      have eqℓ : sys.ℓ n ω s' = Function.leftLim (sys.ℓ n ω) τ := (h0 s' hs'1).2.2.2.1
      have hℓs' : sys.ℓ n ω s' = j := by
        rw [(no_arrival hsol (hζ1.trans hs) hs'2.1 (hs'2.2.le.trans hτT.2)
          (hconst s' hs'2).symm).1, hℓs]
      have hql : α n < Primitives.qLeft (sys.q n ω) τ (Function.leftLim (sys.ℓ n ω) τ) := by
        rw [← eqℓ, hℓs', ← eqq]
        exact hq s' ⟨hs.trans hs'2.1, hs'2.2.le.trans (hτ.2.trans ht)⟩
      obtain ⟨-, -, -, -, hℓτ⟩ := arrival_jump hn hsol hsimp hτT harr
      rw [if_neg (not_le.mpr hql)] at hℓτ
      have hge : ((Function.leftLim (sys.ℓ n ω) τ : ℕ) : ℝ) ≤ sys.ℓ n ω τ := by
        split_ifs at hℓτ <;> nlinarith [show (0 : ℝ) ≤ D.Δ from by positivity]
      have hge' : Function.leftLim (sys.ℓ n ω) τ ≤ sys.ℓ n ω τ := by exact_mod_cast hge
      have hτj : sys.ℓ n ω τ = j := by
        have := hℓ τ ⟨hs.trans hτ.1.le, hτ.2.trans ht⟩
        rw [← eqℓ, hℓs'] at hge'
        omega
      have hmono2 := N_mono sys.toPrimitives n ω (hζ1.trans hs |>.trans hτ.1.le) hτ.2
        (ht.trans hζ2)
      exact ih (hs.trans hτ.1.le) hτ.2 ht hτj (by omega)

end UnknownLoads.Refined.P13

namespace UnknownLoads.Refined.P13

open UnknownLoads.Refined UnknownLoads.Refined.Ev UnknownLoads.Refined.P9
  UnknownLoads.Refined.P10 UnknownLoads.Refined.P11

variable {D : LoadData} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}

/-- (17): `n^γ sup_{s ≤ T} |δₙ(s, j)| → 0` on a nice path. -/
lemma delta_small (sys : System D Ω P α) (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    {γ : ℝ} (hγ : γ ∈ Ico (0 : ℝ) (1 / 2)) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc 0 D.T, (n : ℝ) ^ γ * |sys.delta n ω s j| ≤ η := by
  obtain ⟨-, hss, -, -, -, -, -, h12a, h12c⟩ := hω
  set η' := η / ((j : ℝ) + 1) with hη'
  have hη'pos : 0 < η' := div_pos hη (by positivity)
  have F0 := h12a γ hγ η' hη'pos
  have Fi : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.Icc 1 j, ∀ x ∈ Icc 0 (D.mu * i * D.T),
      (n : ℝ) ^ γ * |(1 / (n : ℝ)) * ((sys.N i).count ((n : ℝ) * x) ω : ℝ) - x| ≤ η' := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact h12c γ hγ i hi.1 η' hη'pos
  filter_upwards [F0, Fi, eventually_ge_atTop 1] with n h0 hi hn s hs
  have hsol := (hss n hn).1
  have hnγ : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hterm : ∀ i ∈ Finset.Icc 1 j, (n : ℝ) ^ γ *
      |sys.dep n ω s i - ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))|
        ≤ η' := by
    intro i hi'
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi').1
    have := hi i hi' _ (clock_mem hsol i hs)
    unfold System.dep Primitives.departureProc
    rw [if_neg (by omega)]
    exact this
  unfold System.delta
  have htri : |(1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s -
      ∑ i ∈ Finset.Icc 1 j, (sys.dep n ω s i -
        ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1)))| ≤
      |(1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s| +
        ∑ i ∈ Finset.Icc 1 j, |sys.dep n ω s i -
          ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))| :=
    (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
  calc (n : ℝ) ^ γ * |_| ≤ (n : ℝ) ^ γ * (|(1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) -
        D.cumRate s| + ∑ i ∈ Finset.Icc 1 j, |sys.dep n ω s i -
          ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))|) :=
        mul_le_mul_of_nonneg_left htri hnγ
    _ = (n : ℝ) ^ γ * |(1 / (n : ℝ)) * (sys.arrivals n ω s : ℝ) - D.cumRate s| +
        ∑ i ∈ Finset.Icc 1 j, (n : ℝ) ^ γ * |sys.dep n ω s i -
          ∫ r in (0 : ℝ)..s, D.mu * i * (sys.q n ω r i - sys.q n ω r (i + 1))| := by
        rw [mul_add, Finset.mul_sum]
    _ ≤ η' + ∑ _i ∈ Finset.Icc 1 j, η' := add_le_add (h0 s hs) (Finset.sum_le_sum hterm)
    _ = η := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, hη']
        push_cast; field_simp; ring

theorem lemma13 (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα_rate : ∃ κ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) ^ γ₀ * (1 - α n))
    (m : ℕ) (a b : ℝ) (hbd : D.IsBounded sys.q0 m a b)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (j : ℕ) (hj : ∃ i : ℕ, i ≤ m ∧ j = i * D.Δ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (ε : ℝ) (hε : 0 < ε) (ζ₁ ζ₂ : ℕ → ℝ) (hζ : ∀ k, a + ε ≤ ζ₁ k ∧ ζ₁ k ≤ ζ₂ k ∧ ζ₂ k ≤ b)
    (hyp : ∀ k, sys.q (φ k) ω (ζ₁ k) j = 1 ∧ ∀ t ∈ Icc (ζ₁ k) (ζ₂ k), sys.ℓ (φ k) ω t ≤ j) :
    ∀ γ ∈ Ico (0 : ℝ) (1 / 2), ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (ζ₁ k) (ζ₂ k),
      sys.ℓ (φ k) ω t = j ∧ 1 - (φ k : ℝ) ^ (-γ) ≤ sys.q (φ k) ω t j := by
  intro γ hγ
  have hω' := hω
  obtain ⟨hinitω, hss, -, -, -, ⟨nT, hnT⟩, -, h12a, -⟩ := hω'
  obtain ⟨ha0, hab, hbT, hmρ, -, -⟩ := hbd
  have hφ1 : ∀ k, 1 ≤ φ k := fun k => hφ₀.trans (hφ.monotone (Nat.zero_le k))
  have hμ := D.mu_pos
  have hζT : ∀ k, ∀ t ∈ Icc (ζ₁ k) (ζ₂ k), t ∈ Icc 0 D.T := fun k t ht =>
    ⟨by linarith [(hζ k).1, ht.1], ht.2.trans ((hζ k).2.2.trans hbT)⟩
  obtain ⟨i0, hi0, hj⟩ := hj
  rcases Nat.eq_zero_or_pos i0 with h0 | hpos
  · -- `j = 0`: trivial
    have hj0 : j = 0 := by rw [hj, h0, zero_mul]
    refine Eventually.of_forall (fun k t ht => ?_)
    have hℓ := (hyp k).2 t ht
    rw [hj0] at hℓ ⊢
    refine ⟨by omega, ?_⟩
    rw [((hss (φ k) (hφ1 k)).1.2.2.1 t (hζT k t ht)).1]
    have : 0 ≤ (φ k : ℝ) ^ (-γ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hj1 : 1 ≤ j := hj ▸ (Nat.mul_le_mul hpos D.one_le_Δ : 1 * 1 ≤ i0 * D.Δ)
  have hdj : D.Δ ∣ j := hj ▸ Dvd.intro_left _ rfl
  have hjm : (j : ℝ) ≤ m * D.Δ := by
    rw [hj]; push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi0) (by positivity)
  -- `λ ≥ µ j` on `[a, b]`
  have hρbdd' : BddBelow (D.rho '' Icc a b) := ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (D.lam_nonneg x ⟨ha0.trans hx.1, hx.2.trans hbT⟩) hμ.le⟩
  have hρge : ∀ x ∈ Icc a b, D.rhoMin a b ≤ D.rho x := fun x hx =>
    csInf_le hρbdd' (mem_image_of_mem _ hx)
  have hlam : ∀ s ∈ Icc a b, D.mu * j ≤ D.lam s := by
    intro s hs
    have h1 := hρge s hs
    simp only [LoadData.rho] at h1
    rw [le_div_iff₀ hμ] at h1
    nlinarith
  have hρmin0 : 0 < D.rhoMin a b := lt_of_le_of_lt (by positivity) hmρ
  -- constants
  obtain ⟨κ, hκ, hκev⟩ := hα_rate
  set γs := max γ γ₀ with hγs
  have hγs' : γs ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨le_max_of_le_left hγ.1, max_lt hγ.2 hγ₀.2⟩
  set η := min κ 1 / 4 with hη
  have hηpos : 0 < η := by positivity
  have haε : a + ε ≤ b := ((hζ 0).1.trans (hζ 0).2.1).trans (hζ 0).2.2
  have haεT : a + ε ∈ Icc 0 D.T := ⟨by linarith, haε.trans hbT⟩
  set c0 := D.mu * D.rhoMin a b * ε with hc0
  have hc0pos : 0 < c0 := by positivity
  have hcum : c0 ≤ D.cumRate (a + ε) := by
    have h1 := cumRate_sub D ha0 (by linarith) haεT.2
    have h2 := cumRate_nonneg D ha0 (hab.trans hbT)
    have hmono := intervalIntegral.integral_mono_on (a := a) (b := a + ε)
      (f := fun _ => D.mu * D.rhoMin a b) (g := D.lam) (by linarith) intervalIntegrable_const
      (lam_int D ha0 (by linarith) haεT.2) (fun x hx => by
        have h3 := hρge x ⟨hx.1, hx.2.trans haε⟩
        simp only [LoadData.rho] at h3
        rw [le_div_iff₀ hμ] at h3; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have : a + ε - a = ε := by ring
    rw [this] at hmono
    rw [hc0]; linarith
  -- eventual properties in `n`
  have hpow1 : ∀ g : ℝ, g < 1 → Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - g)) atTop atTop :=
    fun g hg => (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have E7 := (hpow1 γ₀ (by linarith [hγ₀.2])).eventually_ge_atTop ((j : ℝ) / (κ / 4))
  have E8 := (hpow1 γ (by linarith [hγ.2])).eventually_ge_atTop ((j : ℝ) / (1 / 4))
  have E5 := h12a 0 ⟨le_rfl, by norm_num⟩ (c0 / 2) (by positivity)
  have E6 : ∀ᶠ n : ℕ in atTop, ((BT : ℝ) + 1) ≤ (n : ℝ) * (c0 / 2) := by
    have := tendsto_natCast_atTop_atTop (R := ℝ)
    filter_upwards [this.eventually_ge_atTop (((BT : ℝ) + 1) / (c0 / 2))] with n hn
    rwa [div_le_iff₀ (by positivity)] at hn
  have E4 := delta_small sys BT ω hω hγs' j hηpos
  have E2 := alpha_ev γ₀ hγ₀ ⟨κ, hκ, hκev⟩
  have Eall := (eventually_ge_atTop (max nT 1)).and (E2.and (hκev.and (E4.and (E5.and
    (E6.and (E7.and E8))))))
  filter_upwards [hφ.tendsto_atTop.eventually Eall] with k hk
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := hk
  set n := φ k with hn_def
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) e1
  have hnT' : nT ≤ n := le_trans (le_max_left _ _) e1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hsol, hsimp⟩ := hss n hn1
  obtain ⟨-, hinit, hdvd, -, -⟩ := hinitω n hn1
  -- many arrivals by `a + ε`
  have hNa : BT + 1 ≤ sys.arrivals n ω (a + ε) := by
    have f := e5 (a + ε) haεT
    rw [Real.rpow_zero, one_mul, abs_le] at f
    have h1 : c0 / 2 ≤ (1 / (n : ℝ)) * (sys.arrivals n ω (a + ε) : ℝ) := by linarith
    have h2 : (n : ℝ) * ((1 / (n : ℝ)) * (sys.arrivals n ω (a + ε) : ℝ)) =
        sys.arrivals n ω (a + ε) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hnpos.le
    rw [h2] at h3
    have : ((BT + 1 : ℕ) : ℝ) ≤ sys.arrivals n ω (a + ε) := by push_cast; linarith
    exact_mod_cast this
  have hinv := inv_after hn1 hsol hsimp e2 hinit (BT := BT)
    (fun t ht => (hnT n hnT' t ht).2) haεT hNa
  -- the error `E(n) = 2 M + j/n` with `M = η n^{-γs}`
  set M := η * (n : ℝ) ^ (-γs) with hM
  have hδ : ∀ s ∈ Icc 0 D.T, |sys.delta n ω s j| ≤ M := by
    intro s hs
    have h := e4 s hs
    have hpos : 0 < (n : ℝ) ^ γs := Real.rpow_pos_of_pos hnpos _
    rw [hM, Real.rpow_neg hnpos.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
    linarith
  have hpowle : ∀ g : ℝ, g ≤ γs → (n : ℝ) ^ (-γs) ≤ (n : ℝ) ^ (-g) := fun g hg =>
    Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  have hjn : ∀ g : ℝ, ∀ c > (0 : ℝ), (j : ℝ) / c ≤ (n : ℝ) ^ (1 - g) →
      (j : ℝ) / n ≤ c * (n : ℝ) ^ (-g) := by
    intro g c hc h
    rw [div_le_iff₀ hc] at h
    have e : (n : ℝ) ^ (1 - g) = (n : ℝ) * (n : ℝ) ^ (-g) := by
      rw [show (1 : ℝ) - g = 1 + -g by ring, Real.rpow_add hnpos, Real.rpow_one]
    rw [e] at h
    rw [div_le_iff₀ hnpos]
    nlinarith
  have hE1 : 2 * M + (j : ℝ) / n < 1 - α n := by
    have h1 := hjn γ₀ (κ / 4) (by positivity) e7
    have h2 : M ≤ κ / 4 * (n : ℝ) ^ (-γ₀) := by
      rw [hM]
      exact mul_le_mul (by rw [hη]; linarith [min_le_left κ 1]) (hpowle γ₀ (le_max_right _ _))
        (Real.rpow_nonneg hnpos.le _) (by positivity)
    have h3 : κ * (n : ℝ) ^ (-γ₀) ≤ 1 - α n := by
      have e : (n : ℝ) ^ γ₀ * (n : ℝ) ^ (-γ₀) = 1 := by
        rw [← Real.rpow_add hnpos]; simp
      have := mul_le_mul_of_nonneg_right e3 (Real.rpow_nonneg hnpos.le (-γ₀))
      calc κ * (n : ℝ) ^ (-γ₀) ≤ (n : ℝ) ^ γ₀ * (1 - α n) * (n : ℝ) ^ (-γ₀) := this
        _ = (1 - α n) * ((n : ℝ) ^ γ₀ * (n : ℝ) ^ (-γ₀)) := by ring
        _ = 1 - α n := by rw [e, mul_one]
    have hp : 0 < (n : ℝ) ^ (-γ₀) := Real.rpow_pos_of_pos hnpos _
    nlinarith
  have hE2 : 2 * M + (j : ℝ) / n < (n : ℝ) ^ (-γ) := by
    have h1 := hjn γ (1 / 4) (by norm_num) e8
    have h2 : M ≤ 1 / 4 * (n : ℝ) ^ (-γ) := by
      rw [hM]
      exact mul_le_mul (by rw [hη]; linarith [min_le_right κ 1]) (hpowle γ (le_max_left _ _))
        (Real.rpow_nonneg hnpos.le _) (by norm_num)
    have hp : 0 < (n : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hnpos _
    nlinarith
  -- the mass bound on `[ζ₁, ζ₂]`
  obtain ⟨hq1, hℓ⟩ := hyp k
  obtain ⟨hz1, hz2, hz3⟩ := hζ k
  have hz1T : ζ₁ k ∈ Icc 0 D.T := ⟨by linarith, by linarith⟩
  have hqb : ∀ t ∈ Icc (ζ₁ k) (ζ₂ k), 1 - (2 * M + (j : ℝ) / n) ≤ sys.q n ω t j := by
    intro t ht
    exact mass_lower hn1 hsol hsimp hdvd hdj hj1 (fun s hs => (hnT n hnT' s hs).1) hz1T.1 ht.1
      (ht.2.trans (hz3.trans hbT)) hq1 (fun s hs => hℓ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs => hinv s ⟨hz1.trans hs.1, hs.2.trans (ht.2.trans (hz3.trans hbT))⟩)
      (fun s hs => hlam s ⟨by linarith [hs.1], hs.2.trans (ht.2.trans hz3)⟩) hδ
  -- `ℓ(ζ₁) = j`
  have hℓ1 : sys.ℓ n ω (ζ₁ k) = j := by
    have h1 := hℓ (ζ₁ k) ⟨le_rfl, hz2⟩
    by_contra hne
    have hdl := ell_dvd hsol hdvd hz1T
    have h2 := dvd_add_le hdl hdj (lt_of_le_of_ne h1 hne)
    have hQ := hsol.2.2.1 (ζ₁ k) hz1T
    have h3 := antitone_nat_of_succ_le hQ.2.2 h2
    have h4 := hinv (ζ₁ k) ⟨hz1, hz1T.2⟩
    rw [hq1] at h3
    linarith
  intro t ht
  have hstay := ell_stays hn1 hsol hsimp (j := j) hz1T.1 (hz3.trans hbT) hℓ
    (fun s hs => by linarith [hqb s hs]) _ le_rfl ht.1 ht.2 hℓ1 le_rfl
  exact ⟨hstay, by linarith [hqb t ht]⟩

end UnknownLoads.Refined.P13


open UnknownLoads.Refined in
theorem solution (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α : ℕ → ℝ}
    (sys : System D Ω P α)
    (γ₀ : ℝ) (hγ₀ : γ₀ ∈ Ioo (0 : ℝ) (1 / 2))
    (hα_lim : Tendsto α atTop (𝓝 1))
    (hα_rate : ∃ κ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, κ ≤ (n : ℝ) ^ γ₀ * (1 - α n))
    (m : ℕ) (a b : ℝ) (hbd : D.IsBounded sys.q0 m a b)
    (BT : ℕ) (ω : Ω) (hω : sys.IsNicePath BT ω)
    (j : ℕ) (hj : ∃ i : ℕ, i ≤ m ∧ j = i * D.Δ)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hφ₀ : 1 ≤ φ 0)
    (ε : ℝ) (hε : 0 < ε) (ζ₁ ζ₂ : ℕ → ℝ) (hζ : ∀ k, a + ε ≤ ζ₁ k ∧ ζ₁ k ≤ ζ₂ k ∧ ζ₂ k ≤ b)
    (hyp : ∀ k, sys.q (φ k) ω (ζ₁ k) j = 1 ∧ ∀ t ∈ Icc (ζ₁ k) (ζ₂ k), sys.ℓ (φ k) ω t ≤ j) :
    ∀ γ ∈ Ico (0 : ℝ) (1 / 2), ∀ᶠ k : ℕ in atTop, ∀ t ∈ Icc (ζ₁ k) (ζ₂ k),
      sys.ℓ (φ k) ω t = j ∧ 1 - (φ k : ℝ) ^ (-γ) ≤ sys.q (φ k) ω t j :=
  UnknownLoads.Refined.P13.lemma13 D sys γ₀ hγ₀ hα_rate m a b hbd BT ω hω j hj φ hφ hφ₀ ε hε
    ζ₁ ζ₂ hζ hyp
