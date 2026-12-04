-- Prove2me | solution 1 for YangMills.wilson_action_reflection_positivity
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-04T17:43:41.864742+00:00
-- url     : https://prove2.me/submissions/f303b2a6-1d6a-4818-a7b4-c0e460a58452

import Definitions.hex_e8.hex_5c.Def_YangMills_Wilson_lattice
import Mathlib


/-! Link reflection positivity of SU(N) Wilson lattice gauge theory on the even torus. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Finset

/-! ## a positive kernel -/

namespace CL.K

theorem exp_kernel {Y κ : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] [Fintype κ]
    (h : Y → ℝ) (hh : Integrable h ν) (φ : κ → Y → ℝ) (hφ : ∀ k, Measurable (φ k)) (B : ℝ) (hB : ∀ k y, |φ k y| ≤ B)
    (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ ∫ z : Y × Y, h z.1 * h z.2 * Real.exp (t * ∑ k, φ k z.1 * φ k z.2) ∂(ν.prod ν) := by
  classical
  set s : Y × Y → ℝ := fun z => t * ∑ k, φ k z.1 * φ k z.2 with hs
  set M : ℝ := t * ∑ _k : κ, |B| * |B| with hM
  have sm : Measurable s := (Finset.measurable_sum _ (fun k _ =>
    ((hφ k).comp measurable_fst).mul ((hφ k).comp measurable_snd))).const_mul t
  have sb : ∀ z, |s z| ≤ M := by
    intro z
    simp only [hs, hM, abs_mul, abs_of_nonneg ht]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ => ?_))) ht
    rw [abs_mul]
    exact mul_le_mul ((hB k _).trans (le_abs_self _)) ((hB k _).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _)
  have hhh : Integrable (fun z : Y × Y => h z.1 * h z.2) (ν.prod ν) := hh.mul_prod hh
  set term : ℕ → Y × Y → ℝ := fun n z => h z.1 * h z.2 * (s z ^ n / n.factorial) with hterm
  have lim : Tendsto (fun m => ∫ z, ∑ n ∈ range m, term n z ∂(ν.prod ν)) atTop
      (𝓝 (∫ z, h z.1 * h z.2 * Real.exp (s z) ∂(ν.prod ν))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |h z.1 * h z.2| * Real.exp M) (fun m => ?_)
      (hhh.abs.mul_const _) (fun m => ae_of_all _ (fun z => ?_)) (ae_of_all _ (fun z => ?_))
    · exact Finset.aestronglyMeasurable_fun_sum _ (fun n _ =>
        hhh.aestronglyMeasurable.mul ((sm.pow_const n).div_const _).aestronglyMeasurable)
    · simp only [hterm, ← mul_sum, Real.norm_eq_abs, abs_mul (h z.1 * h z.2)]
      refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      have : ∀ n ∈ range m, |s z ^ n / n.factorial| ≤ M ^ n / n.factorial := by
        intro n _
        rw [abs_div, abs_pow, Nat.abs_cast]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (sb z) n) (Nat.cast_nonneg _)
      exact (sum_le_sum this).trans (Real.sum_le_exp_of_nonneg ((abs_nonneg _).trans (sb z)) m)
    · simp only [hterm, ← mul_sum]
      refine Tendsto.const_mul _ ?_
      have := (NormedSpace.expSeries_div_hasSum_exp (s z)).tendsto_sum_nat
      rwa [← Real.exp_eq_exp_ℝ] at this
  refine ge_of_tendsto' lim (fun m => ?_)
  have ti : ∀ n, Integrable (term n) (ν.prod ν) := by
    intro n
    refine (hhh.abs.mul_const (M ^ n / n.factorial)).mono'
      (hhh.aestronglyMeasurable.mul ((sm.pow_const n).div_const _).aestronglyMeasurable) (ae_of_all _ (fun z => ?_))
    simp only [hterm, Real.norm_eq_abs, abs_mul (h z.1 * h z.2)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_div, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (sb z) n) (Nat.cast_nonneg _)
  rw [integral_finsetSum _ (fun n _ => ti n)]
  refine sum_nonneg (fun n _ => ?_)
  set Φ : (Fin n → κ) → Y → ℝ := fun p y => ∏ i, φ (p i) y with hΦ
  have Φm : ∀ p, Measurable (Φ p) := fun p => Finset.measurable_prod _ (fun i _ => hφ _)
  have Φb : ∀ p y, |Φ p y| ≤ |B| ^ n := by
    intro p y
    simp only [hΦ, abs_prod]
    refine (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (hB _ _).trans (le_abs_self B))).trans ?_
    simp
  have hΦi : ∀ p, Integrable (fun y => h y * Φ p y) ν := fun p =>
    (hh.abs.mul_const (|B| ^ n)).mono' (hh.aestronglyMeasurable.mul (Φm p).aestronglyMeasurable)
      (ae_of_all _ (fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (Φb p y) (abs_nonneg _)))
  have e : term n = fun z => (t ^ n / n.factorial) * ∑ p : Fin n → κ, (h z.1 * Φ p z.1) * (h z.2 * Φ p z.2) := by
    funext z
    simp only [hterm, hs, mul_pow, Fintype.sum_pow]
    rw [mul_sum, sum_div, mul_sum, mul_sum]
    refine sum_congr rfl (fun p _ => ?_)
    simp only [hΦ]
    rw [prod_mul_distrib]
    ring
  rw [e, integral_const_mul, integral_finsetSum _ (fun p _ => (hΦi p).mul_prod (hΦi p))]
  refine mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (sum_nonneg (fun p _ => ?_))
  rw [integral_prod_mul (fun y => h y * Φ p y) (fun y => h y * Φ p y)]
  exact mul_self_nonneg _

end CL.K

namespace CL.K

/-- the substitution `c = σ(u⁻¹ v)`: pushing `((a, v), (b, u))` to `(σ(u⁻¹v), (a, b))`, for abstract factors -/
theorem sub_mp {A C : Type*} [MeasurableSpace A] [MeasurableSpace C] [Group C] [MeasurableMul₂ C] [MeasurableInv C]
    (μA : Measure A) (μC : Measure C) [IsProbabilityMeasure μA] [IsProbabilityMeasure μC] [μC.IsMulLeftInvariant]
    (sg : C → C) (hsg : MeasurePreserving sg μC μC) :
    MeasurePreserving (fun z : (A × C) × (A × C) => (sg (z.2.2⁻¹ * z.1.2), (z.1.1, z.2.1)))
      ((μA.prod μC).prod (μA.prod μC)) (μC.prod (μA.prod μA)) := by
  have s0 : MeasurePreserving (Prod.map (Prod.swap : A × C → C × A) (Prod.swap : A × C → C × A))
      ((μA.prod μC).prod (μA.prod μC)) ((μC.prod μA).prod (μC.prod μA)) :=
    (Measure.measurePreserving_swap).prod Measure.measurePreserving_swap
  have s1 := measurePreserving_prodAssoc μC μA (μC.prod μA)
  have s2 := (MeasurePreserving.id μC).prod ((measurePreserving_prodAssoc μA μC μA).symm _)
  have s3 := (MeasurePreserving.id μC).prod
    ((Measure.measurePreserving_swap (μ := μA) (ν := μC)).prod (MeasurePreserving.id μA))
  have s4 := (MeasurePreserving.id μC).prod (measurePreserving_prodAssoc μC μA μA)
  have s5 := (measurePreserving_prodAssoc μC μC (μA.prod μA)).symm _
  have s6 := (Measure.measurePreserving_swap (μ := μC) (ν := μC)).prod (MeasurePreserving.id (μA.prod μA))
  have mul : MeasurePreserving (fun y : C × C => y.1⁻¹ * y.2) (μC.prod μC) μC :=
    measurePreserving_snd.comp (measurePreserving_prod_inv_mul μC μC)
  have all := (hsg.comp mul).prod (MeasurePreserving.id (μA.prod μA))
  exact all.comp (s6.comp (s5.comp (s4.comp (s3.comp (s2.comp (s1.comp s0))))))

end CL.K

namespace CL.LR
open YangMills

variable {L N : ℕ}

instance : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin N → Fin N → ℂ))
instance : SecondCountableTopology (SU N) := TopologicalSpace.Subtype.secondCountableTopology _

theorem coe_inv (g : SU N) : ((g⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = star (g : Matrix (Fin N) (Fin N) ℂ) := rfl

instance : ContinuousInv (SU N) := ⟨continuous_induced_rng.mpr (continuous_subtype_val.star)⟩
instance : IsTopologicalGroup (SU N) := ⟨⟩

/-! ### geometry of the even torus -/

def te (l : Link L) : Link L :=
  if l.2 = 0 then (shift (siteRefl l.1) 0 (-1), 0) else (siteRefl l.1, l.2)

theorem te_dir (l : Link L) : (te l).2 = l.2 := by unfold te; split <;> simp_all

theorem sr0 (x : Site L) : siteRefl x 0 = 1 - x 0 := by simp [siteRefl]
theorem sr_ne (x : Site L) (μ : Fin 4) (h : μ ≠ 0) : siteRefl x μ = x μ := by simp [siteRefl, Function.update_of_ne h]
theorem sh_same (x : Site L) (μ : Fin 4) (k : ℤ) : shift x μ k μ = x μ + (k : ZMod (L + 1)) := by simp [shift]
theorem sh_ne (x : Site L) (μ ν : Fin 4) (k : ℤ) (h : ν ≠ μ) : shift x μ k ν = x ν := by
  simp [shift, Function.update_of_ne h]

theorem tsite0 (x : Site L) : shift (siteRefl x) 0 (-1) 0 = - x 0 := by
  rw [sh_same, sr0]; push_cast; ring

theorem tsite_ne (x : Site L) (μ : Fin 4) (h : μ ≠ 0) : shift (siteRefl x) 0 (-1) μ = x μ := by
  rw [sh_ne _ _ _ _ h, sr_ne _ _ h]

theorem tsite_tsite (x : Site L) : shift (siteRefl (shift (siteRefl x) 0 (-1))) 0 (-1) = x := by
  funext μ
  by_cases h : μ = 0
  · subst h; rw [tsite0, tsite0, neg_neg]
  · rw [tsite_ne _ _ h, tsite_ne _ _ h]

theorem sr_sr (x : Site L) : siteRefl (siteRefl x) = x := by
  funext μ
  by_cases h : μ = 0
  · subst h; rw [sr0, sr0]; ring
  · rw [sr_ne _ _ h, sr_ne _ _ h]

theorem te_te (l : Link L) : te (te l) = l := by
  obtain ⟨x, μ⟩ := l
  by_cases h : μ = 0
  · subst h
    simp only [te, if_true, tsite_tsite]
  · simp only [te, if_neg h, sr_sr]

/-- crossing links: temporal links met by the two reflection hyperplanes -/
def cross (l : Link L) : Prop := l.2 = 0 ∧ ((l.1 0).val = 0 ∨ (l.1 0).val = (L + 1) / 2)

instance : DecidablePred (cross (L := L)) := fun l => by unfold cross; infer_instance
instance : DecidablePred (PosLink (L := L)) := fun l => by unfold PosLink; infer_instance

theorem val_neg' (v : ZMod (L + 1)) : (-v).val = if v.val = 0 then 0 else L + 1 - v.val := by
  rw [ZMod.neg_val]
  by_cases h : v = 0
  · simp [h]
  · rw [if_neg h, if_neg (fun c => h ((ZMod.val_eq_zero v).mp c))]

theorem val_refl (hL : 2 ∣ (L + 1)) (v : ZMod (L + 1)) :
    (1 - v).val = if v.val ≤ 1 then 1 - v.val else L + 2 - v.val := by
  obtain ⟨m, hm⟩ := hL
  have hv := ZMod.val_lt v
  have e : (1 - v) = (((if v.val ≤ 1 then 1 - v.val else L + 2 - v.val : ℕ)) : ZMod (L + 1)) := by
    split
    · rename_i h
      rw [Nat.cast_sub h, Nat.cast_one, ZMod.natCast_zmod_val]
    · rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
      have : ((L + 2 : ℕ) : ZMod (L + 1)) = 1 := by
        have : ((L + 2 : ℕ) : ZMod (L + 1)) = ((L + 1 : ℕ) : ZMod (L + 1)) + 1 := by push_cast; ring
        rw [this, ZMod.natCast_self, zero_add]
      rw [this]
  rw [e, ZMod.val_natCast_of_lt]
  split <;> omega

theorem te_cross (l : Link L) (h : cross l) (hL : 2 ∣ (L + 1)) : te l = l := by
  obtain ⟨x, μ⟩ := l
  obtain ⟨h0, ht⟩ := h
  simp only at h0 ht
  subst h0
  simp only [te, if_true]
  refine Prod.ext ?_ rfl
  funext ν
  show shift (siteRefl x) 0 (-1) ν = x ν
  by_cases hν : ν = 0
  · subst hν
    rw [tsite0]
    apply ZMod.val_injective
    rw [val_neg']
    obtain ⟨m, hm⟩ := hL
    split <;> omega
  · rw [tsite_ne _ _ hν]

theorem classes (hL : 2 ∣ (L + 1)) (l : Link L) : cross l ∨ PosLink l ∨ PosLink (te l) := by
  obtain ⟨x, μ⟩ := l
  obtain ⟨m, hm⟩ := hL
  have hv := ZMod.val_lt (x 0)
  unfold cross PosLink
  by_cases h : μ = 0
  · subst h
    simp only [te, if_true, tsite0, val_neg', true_and]
    split <;> omega
  · simp only [te, if_neg h, h, false_and, false_or, if_false, sr0, val_refl ⟨m, hm⟩]
    split <;> omega

theorem pos_not (hL : 2 ∣ (L + 1)) (l : Link L) (hp : PosLink l) : ¬ cross l ∧ ¬ PosLink (te l) := by
  obtain ⟨x, μ⟩ := l
  obtain ⟨m, hm⟩ := hL
  have hv := ZMod.val_lt (x 0)
  unfold cross PosLink at *
  by_cases h : μ = 0
  · subst h
    simp only [te, if_true, tsite0, val_neg', true_and] at hp ⊢
    split <;> omega
  · simp only [te, if_neg h, h, false_and, if_false, sr0, val_refl ⟨m, hm⟩] at hp ⊢
    refine ⟨not_false, ?_⟩
    split <;> omega

/-! ### coordinates -/

abbrev Cl (L : ℕ) := {l : Link L // cross l}
abbrev Pl (L : ℕ) := {l : Link L // PosLink l}

def iv (μ : Fin 4) (g : SU N) : SU N := if μ = 0 then g⁻¹ else g
theorem iv_iv (μ : Fin 4) (g : SU N) : iv μ (iv μ g) = g := by unfold iv; split <;> simp

theorem refl_eq (U : Cfg N L) (l : Link L) : cfgRefl U l = iv l.2 (U (te l)) := by
  unfold cfgRefl iv te
  split <;> rfl

variable (hL : 2 ∣ (L + 1))

def Ph (c : Cl L → SU N) (a b : Pl L → SU N) : Cfg N L := fun l =>
  if hc : cross l then c ⟨l, hc⟩
  else if hp : PosLink l then a ⟨l, hp⟩
  else iv l.2 (b ⟨te l, ((classes hL l).resolve_left hc).resolve_left hp⟩)

theorem Ph_cross (c : Cl L → SU N) (a b : Pl L → SU N) (l : Link L) (h : cross l) : Ph hL c a b l = c ⟨l, h⟩ :=
  dif_pos h

theorem Ph_pos (c : Cl L → SU N) (a b : Pl L → SU N) (l : Link L) (h : PosLink l) : Ph hL c a b l = a ⟨l, h⟩ := by
  unfold Ph
  rw [dif_neg (pos_not hL l h).1, dif_pos h]

theorem Ph_neg (c : Cl L → SU N) (a b : Pl L → SU N) (l : Link L) (h : PosLink (te l)) :
    Ph hL c a b l = iv l.2 (b ⟨te l, h⟩) := by
  have n := pos_not hL (te l) h
  rw [te_te] at n
  have nc : ¬ cross l := fun c => n.1 (by rw [te_cross l c hL]; exact c)
  unfold Ph
  rw [dif_neg nc, dif_neg n.2]

theorem refl_Ph (c : Cl L → SU N) (a b : Pl L → SU N) : cfgRefl (Ph hL c a b) = Ph hL (fun k => (c k)⁻¹) b a := by
  funext l
  rw [refl_eq]
  rcases classes hL l with h | h | h
  · rw [te_cross l h hL, Ph_cross hL c a b l h, Ph_cross hL _ b a l h]
    unfold iv; rw [if_pos h.1]
  · have : PosLink (te (te l)) := by rw [te_te]; exact h
    rw [Ph_neg hL c a b (te l) this, Ph_pos hL _ b a l h, te_dir, iv_iv]
    congr 1
    exact Subtype.ext (te_te l)
  · rw [Ph_pos hL c a b (te l) h, Ph_neg hL _ b a l h]

section Meas
variable [MeasurableSpace (SU N)] [BorelSpace (SU N)]
variable (μG : Measure (SU N)) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant] [μG.IsInvInvariant]

theorem iv_mp (μ : Fin 4) : MeasurePreserving (fun g : SU N => iv μ g) μG μG := by
  unfold iv; split
  · exact Measure.measurePreserving_inv μG
  · exact MeasurePreserving.id _

theorem Ph_meas : Measurable (fun w : (Cl L → SU N) × (Pl L → SU N) × (Pl L → SU N) => Ph hL w.1 w.2.1 w.2.2) := by
  refine measurable_pi_lambda _ (fun l => ?_)
  unfold Ph
  split
  · exact (measurable_pi_apply _).comp measurable_fst
  · split
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
    · unfold iv
      split
      · exact ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)).inv
      · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)

theorem Ph_meas' {Ω : Type*} [MeasurableSpace Ω] (c : Ω → Cl L → SU N) (a b : Ω → Pl L → SU N)
    (hc : Measurable c) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => Ph hL (c w) (a w) (b w)) := by
  have := (Ph_meas (N := N) hL).comp (hc.prodMk (ha.prodMk hb))
  exact this

theorem Ph_mp : MeasurePreserving (fun w : (Cl L → SU N) × (Pl L → SU N) × (Pl L → SU N) => Ph hL w.1 w.2.1 w.2.2)
    ((Measure.pi fun _ => μG).prod ((Measure.pi fun _ => μG).prod (Measure.pi fun _ => μG)))
    (Measure.pi fun _ : Link L => μG) := by
  classical
  refine ⟨Ph_meas hL, (Measure.pi_eq (fun s hs => ?_)).symm⟩
  set s' : Pl L → Set (SU N) := fun p => (fun g => iv p.1.2 g) ⁻¹' s (te p.1) with hs'
  have pre : (fun w : (Cl L → SU N) × (Pl L → SU N) × (Pl L → SU N) => Ph hL w.1 w.2.1 w.2.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (fun z : Cl L => s z.1)) ×ˢ ((Set.univ.pi (fun p : Pl L => s p.1)) ×ˢ (Set.univ.pi s')) := by
    ext ⟨c, a, b⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    have key : ∀ q : Pl L, Ph hL c a b (te q.1) = iv q.1.2 (b q) := by
      intro q
      have h : PosLink (te (te q.1)) := by rw [te_te]; exact q.2
      rw [Ph_neg hL c a b (te q.1) h, te_dir]
      congr 2
      exact Subtype.ext (te_te q.1)
    constructor
    · intro h
      refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
      · have := h q.1; rwa [Ph_cross hL c a b q.1 q.2] at this
      · have := h q.1; rwa [Ph_pos hL c a b q.1 q.2] at this
      · have := h (te q.1)
        rwa [key] at this
    · rintro ⟨hc, ha, hb⟩ l
      rcases classes hL l with h | h | h
      · rw [Ph_cross hL c a b l h]; exact hc ⟨l, h⟩
      · rw [Ph_pos hL c a b l h]; exact ha ⟨l, h⟩
      · have u := hb ⟨te l, h⟩
        simp only [hs', Set.mem_preimage, te_te, te_dir] at u
        rw [Ph_neg hL c a b l h]; exact u
  rw [Measure.map_apply (Ph_meas hL) (MeasurableSet.univ_pi hs), pre, Measure.prod_prod, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have c : ∀ p : Pl L, μG (s' p) = μG (s (te p.1)) := fun p =>
    (iv_mp μG _).measure_preimage (hs _).nullMeasurableSet
  simp only [c]
  set f : Link L → ENNReal := fun l => μG (s l) with hf
  have e1 : ∏ l : Link L, f l = (∏ z : Cl L, f z.1) * ∏ l ∈ univ.filter (fun l : Link L => ¬ cross l), f l := by
    rw [← prod_filter_mul_prod_filter_not univ (fun l : Link L => cross l)]
    congr 1
    exact prod_subtype _ (fun l => by simp) f
  have e2 : ∏ l ∈ univ.filter (fun l : Link L => ¬ cross l), f l
      = (∏ p : Pl L, f p.1) * ∏ p : Pl L, f (te p.1) := by
    rw [← prod_filter_mul_prod_filter_not _ (fun l : Link L => PosLink l)]
    congr 1
    · refine prod_subtype _ (fun l => ?_) f
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(pos_not hL _ h).1, h⟩⟩
    · have inj : Function.Injective (fun p : Pl L => te p.1) := fun a b h => by
        have := congrArg te h
        simp only [te_te] at this
        exact Subtype.ext this
      rw [← prod_image (f := f) (s := univ) (g := fun p : Pl L => te p.1) inj.injOn]
      refine prod_congr ?_ (fun _ _ => rfl)
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hc, hp⟩
        exact ⟨⟨te l, ((classes hL l).resolve_left hc).resolve_left hp⟩, te_te l⟩
      · rintro ⟨p, rfl⟩
        have n := pos_not hL _ p.2
        refine ⟨fun c => n.1 ?_, n.2⟩
        have := te_cross _ c hL
        rw [te_te] at this
        rw [this]; exact c
  rw [e1, e2]

end Meas

/-! ### plaquettes -/

abbrev Plq (L : ℕ) := Site L × Fin 4 × Fin 4

def Bs (L : ℕ) : Finset (Plq L) := univ.filter (fun p => p.2.1 < p.2.2)

noncomputable def act (p : Plq L) (U : Cfg N L) : ℝ := 1 - reTr (plaquette U p.1 p.2.1 p.2.2)

def Pc (p : Plq L) : Prop := p.2.1 = 0 ∧ ((p.1 0).val = 0 ∨ (p.1 0).val = (L + 1) / 2)
def Pp (p : Plq L) : Prop :=
  if p.2.1 = 0 then 1 ≤ (p.1 0).val ∧ (p.1 0).val + 1 ≤ (L + 1) / 2
  else 1 ≤ (p.1 0).val ∧ (p.1 0).val ≤ (L + 1) / 2

instance : DecidablePred (Pc (L := L)) := fun p => by unfold Pc; infer_instance
instance : DecidablePred (Pp (L := L)) := fun p => by unfold Pp; infer_instance

def tp (p : Plq L) : Plq L :=
  if p.2.1 = 0 then (shift (siteRefl p.1) 0 (-1), p.2) else (siteRefl p.1, p.2)

theorem tp_dir (p : Plq L) : (tp p).2 = p.2 := by unfold tp; split <;> rfl

theorem tp_tp (p : Plq L) : tp (tp p) = p := by
  obtain ⟨x, μ, ν⟩ := p
  by_cases h : μ = 0
  · simp only [tp, if_pos h, tsite_tsite]
  · simp only [tp, if_neg h, sr_sr]

theorem lt_ne {μ ν : Fin 4} (h : μ < ν) : ν ≠ 0 := by
  intro e; subst e
  exact absurd h (by simp [Fin.lt_def])

theorem reTr_conj (a b : SU N) : reTr (a * b * a⁻¹) = reTr b := by
  unfold reTr
  have : ((a * b * a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ).trace = ((b : SU N) : Matrix (Fin N) (Fin N) ℂ).trace := by
    show ((a : Matrix (Fin N) (Fin N) ℂ) * (b : Matrix (Fin N) (Fin N) ℂ)
      * ((a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)).trace = _
    rw [Matrix.trace_mul_cycle]
    have : ((a⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) * (a : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      have := congrArg (fun g : SU N => (g : Matrix (Fin N) (Fin N) ℂ)) (inv_mul_cancel a)
      exact this
    rw [this, one_mul]
  rw [this]

theorem reTr_inv (a : SU N) : reTr a⁻¹ = reTr a := by
  unfold reTr
  rw [coe_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp

theorem sh_comm_sr (x : Site L) (ν : Fin 4) (hν : ν ≠ 0) : siteRefl (shift x ν 1) = shift (siteRefl x) ν 1 := by
  funext κ
  by_cases h0 : κ = 0
  · subst h0; rw [sr0, sh_ne _ _ _ _ (Ne.symm hν), sh_ne _ _ _ _ (Ne.symm hν), sr0]
  · rw [sr_ne _ _ h0]
    by_cases h : κ = ν
    · subst h; rw [sh_same, sh_same, sr_ne _ _ h0]
    · rw [sh_ne _ _ _ _ h, sh_ne _ _ _ _ h, sr_ne _ _ h0]

theorem sr_up (x : Site L) : siteRefl (shift x 0 1) = shift (siteRefl x) 0 (-1) := by
  funext κ
  by_cases h0 : κ = 0
  · subst h0; rw [sr0, sh_same, sh_same, sr0]; push_cast; ring
  · rw [sr_ne _ _ h0, sh_ne _ _ _ _ h0, sh_ne _ _ _ _ h0, sr_ne _ _ h0]

theorem sh_down_up (x : Site L) : shift (shift x 0 (-1)) 0 1 = x := by
  funext κ
  by_cases h0 : κ = 0
  · subst h0; rw [sh_same, sh_same]; push_cast; ring
  · rw [sh_ne _ _ _ _ h0, sh_ne _ _ _ _ h0]

theorem sh_sh (x : Site L) (ν : Fin 4) (hν : ν ≠ 0) :
    shift (shift x ν 1) 0 (-1) = shift (shift x 0 (-1)) ν 1 := by
  funext κ
  by_cases h0 : κ = 0
  · subst h0; rw [sh_same, sh_ne _ _ _ _ (Ne.symm hν), sh_ne _ _ _ _ (Ne.symm hν), sh_same]
  · by_cases h : κ = ν
    · subst h; rw [sh_ne _ _ _ _ h0, sh_same, sh_same, sh_ne _ _ _ _ h0]
    · rw [sh_ne _ _ _ _ h0, sh_ne _ _ _ _ h, sh_ne _ _ _ _ h, sh_ne _ _ _ _ h0]

theorem act_refl (U : Cfg N L) (p : Plq L) (hlt : p.2.1 < p.2.2) : act p (cfgRefl U) = act (tp p) U := by
  obtain ⟨x, μ, ν⟩ := p
  simp only at hlt
  have hν := lt_ne hlt
  unfold act
  congr 1
  by_cases hμ : μ = 0
  · subst hμ
    simp only [tp, if_true]
    set y := shift (siteRefl x) 0 (-1) with hy
    have a1 : te (x, (0 : Fin 4)) = (y, 0) := by simp only [te, if_true, hy]
    have a2 : te (shift x 0 1, ν) = (y, ν) := by simp only [te, if_neg hν, sr_up, hy]
    have a3 : te (shift x ν 1, (0 : Fin 4)) = (shift y ν 1, 0) := by
      simp only [te, if_true, sh_comm_sr x ν hν, sh_sh _ ν hν, hy]
    have a4 : te (x, ν) = (shift y 0 1, ν) := by simp only [te, if_neg hν, hy, sh_down_up]
    have l : plaquette (cfgRefl U) x 0 ν = (U (y, 0))⁻¹ * (plaquette U y 0 ν)⁻¹ * ((U (y, 0))⁻¹)⁻¹ := by
      unfold plaquette
      simp only [refl_eq, a1, a2, a3, a4, iv, if_true, if_neg hν, inv_inv, mul_inv_rev]
      group
    rw [l, reTr_conj, reTr_inv]
  · simp only [tp, if_neg hμ]
    have a1 : te (x, μ) = (siteRefl x, μ) := by simp only [te, if_neg hμ]
    have a2 : te (shift x μ 1, ν) = (shift (siteRefl x) μ 1, ν) := by simp only [te, if_neg hν, sh_comm_sr x μ hμ]
    have a3 : te (shift x ν 1, μ) = (shift (siteRefl x) ν 1, μ) := by simp only [te, if_neg hμ, sh_comm_sr x ν hν]
    have a4 : te (x, ν) = (siteRefl x, ν) := by simp only [te, if_neg hν]
    have l : plaquette (cfgRefl U) x μ ν = plaquette U (siteRefl x) μ ν := by
      unfold plaquette
      simp only [refl_eq, a1, a2, a3, a4, iv, if_neg hμ, if_neg hν]
    rw [l]

include hL in
theorem tp_class (p : Plq L) : (Pp (tp p) ↔ ¬ Pc p ∧ ¬ Pp p) := by
  obtain ⟨x, μ, ν⟩ := p
  obtain ⟨m, hm⟩ := hL
  have hv := ZMod.val_lt (x 0)
  unfold Pp Pc
  by_cases h : μ = 0
  · simp only [tp, if_pos h, tsite0, val_neg', h, true_and, if_true]
    split <;> omega
  · simp only [tp, if_neg h, h, false_and, not_false_eq_true, true_and, if_false, sr0, val_refl ⟨m, hm⟩]
    split <;> omega

noncomputable def Sc (U : Cfg N L) : ℝ := ∑ p ∈ (Bs L).filter Pc, act p U
noncomputable def Sp (U : Cfg N L) : ℝ := ∑ p ∈ (Bs L).filter Pp, act p U

include hL in
theorem action_split (β : ℝ) (U : Cfg N L) : wilsonAction β U = β * (Sc U + Sp U + Sp (cfgRefl U)) := by
  have e : ∑ x : Site L, plaqDensity U x = ∑ p ∈ Bs L, act p U := by
    unfold Bs plaqDensity
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
    rfl
  have mir : Sp (cfgRefl U) = ∑ p ∈ (Bs L).filter (fun p => ¬ Pc p ∧ ¬ Pp p), act p U := by
    unfold Sp
    have tb : ∀ p : Plq L, p ∈ Bs L → tp p ∈ Bs L := fun p hp => by
      unfold Bs at hp ⊢
      rw [mem_filter] at hp ⊢
      exact ⟨mem_univ _, by rw [tp_dir]; exact hp.2⟩
    refine sum_bij' (fun p _ => tp p) (fun p _ => tp p) ?_ ?_ (fun p _ => tp_tp p) (fun p _ => tp_tp p) ?_
    · intro p hp
      rw [mem_filter] at hp ⊢
      refine ⟨tb p hp.1, (tp_class hL (tp p)).mp ?_⟩
      rw [tp_tp]; exact hp.2
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨tb p hp.1, (tp_class hL p).mpr hp.2⟩
    · intro p hp
      exact act_refl U p (mem_filter.mp (mem_filter.mp hp).1).2
  show β * (∑ x : Site L, plaqDensity U x) = β * (Sc U + Sp U + Sp (cfgRefl U))
  refine congrArg (fun y : ℝ => β * y) (e.trans ?_)
  rw [mir]
  unfold Sc Sp
  rw [← sum_filter_add_sum_filter_not (Bs L) Pc, add_assoc]
  refine congrArg (fun y : ℝ => (∑ p ∈ (Bs L).filter Pc, act p U) + y) ?_
  rw [← sum_filter_add_sum_filter_not ((Bs L).filter (fun p => ¬ Pc p)) Pp, filter_filter, filter_filter]
  refine congrArg (fun y : ℝ => y + ∑ p ∈ (Bs L).filter (fun p => ¬ Pc p ∧ ¬ Pp p), act p U) ?_
  refine sum_congr (filter_congr (fun p _ => ?_)) (fun _ _ => rfl)
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro c
  obtain ⟨m, hm⟩ := hL
  obtain ⟨c0, c1⟩ := c
  unfold Pp at h
  rw [if_pos c0] at h
  omega

/-! ### locality -/

theorem Sp_local (U U' : Cfg N L) (h : ∀ l : Link L, PosLink l → U l = U' l) : Sp U = Sp U' := by
  unfold Sp act
  refine sum_congr rfl (fun p hp => ?_)
  obtain ⟨⟨x, μ, ν⟩, rfl⟩ : ∃ q, q = p := ⟨p, rfl⟩
  have hlt : μ < ν := (mem_filter.mp (mem_filter.mp hp).1).2
  have hp' := (mem_filter.mp hp).2
  have hν := lt_ne hlt
  unfold Pp at hp'
  have t0 : ∀ κ : Fin 4, κ ≠ 0 → shift x κ 1 0 = x 0 := fun κ h => sh_ne _ _ _ _ (Ne.symm h)
  have hv := ZMod.val_lt (x 0)
  have four : PosLink (x, μ) ∧ PosLink (shift x μ 1, ν) ∧ PosLink (shift x ν 1, μ) ∧ PosLink (x, ν) := by
    unfold PosLink
    by_cases hμ : μ = 0
    · subst hμ
      simp only [if_true, if_neg hν, t0 ν hν] at hp' ⊢
      have up : (shift x 0 1 0).val = (x 0).val + 1 := by
        rw [sh_same]
        have e : x 0 + ((1 : ℤ) : ZMod (L + 1)) = (((x 0).val + 1 : ℕ) : ZMod (L + 1)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [e, ZMod.val_natCast_of_lt (by omega)]
      rw [up]
      omega
    · simp only [if_neg hμ, if_neg hν, t0 μ hμ, t0 ν hν] at hp' ⊢
      exact ⟨hp', hp', hp', hp'⟩
  unfold plaquette
  rw [h _ four.1, h _ four.2.1, h _ four.2.2.1, h _ four.2.2.2]

/-! ### the crossing plaquettes -/

/-- the positive link seen by a crossing plaquette -/
def xl (p : Plq L) : Link L := if (p.1 0).val = 0 then (shift p.1 0 1, p.2.2) else (p.1, p.2.2)

include hL in
theorem xl_pos (p : Plq L) (hc : Pc p) (hlt : p.2.1 < p.2.2) : PosLink (xl p) := by
  have hν := lt_ne hlt
  obtain ⟨m, hm⟩ := hL
  obtain ⟨-, ht⟩ := hc
  unfold xl PosLink
  split
  · rename_i h
    simp only [if_neg hν]
    have : (shift p.1 0 1 0).val = 1 := by
      rw [sh_same, (ZMod.val_eq_zero _).mp h, zero_add, Int.cast_one]
      have : Fact (1 < L + 1) := ⟨by omega⟩
      exact ZMod.val_one (L + 1)
    omega
  · simp only [if_neg hν]
    omega

/-- the crossing link at site `y`, oriented from the positive side's mirror -/
def gl (c : Cl L → SU N) (y : Site L) : SU N :=
  if h : cross (y, (0 : Fin 4)) then (if (y 0).val = 0 then c ⟨(y, 0), h⟩ else (c ⟨(y, 0), h⟩)⁻¹) else 1

include hL in
theorem cross_plaq (c : Cl L → SU N) (a b : Pl L → SU N) (p : Plq L) (hc : Pc p) (hlt : p.2.1 < p.2.2) :
    reTr (plaquette (Ph hL c a b) p.1 p.2.1 p.2.2)
      = reTr (gl c p.1 * a ⟨xl p, xl_pos hL p hc hlt⟩ * (gl c (shift p.1 p.2.2 1))⁻¹
          * (b ⟨xl p, xl_pos hL p hc hlt⟩)⁻¹) := by
  have hp := xl_pos hL p hc hlt
  obtain ⟨x, μ, ν⟩ := p
  have hν := lt_ne hlt
  obtain ⟨h0, ht⟩ := hc
  simp only at h0 ht hlt hν ⊢
  subst h0
  have tν : shift x ν 1 0 = x 0 := sh_ne _ _ _ _ (Ne.symm hν)
  have c1 : cross (x, (0 : Fin 4)) := ⟨rfl, ht⟩
  have c2 : cross (shift x ν 1, (0 : Fin 4)) := ⟨rfl, by simpa only [tν] using ht⟩
  by_cases h : (x 0).val = 0
  · have x0 : x 0 = 0 := (ZMod.val_eq_zero _).mp h
    have e : xl ((x, 0, ν) : Plq L) = (shift x 0 1, ν) := if_pos h
    have hp1 : PosLink (shift x 0 1, ν) := e ▸ hp
    have ne : te (x, ν) = (shift x 0 1, ν) := by
      simp only [te, if_neg hν]
      refine Prod.ext ?_ rfl
      funext κ
      show siteRefl x κ = shift x 0 1 κ
      by_cases hκ : κ = 0
      · subst hκ; rw [sr0, sh_same, x0]; push_cast; ring
      · rw [sr_ne _ _ hκ, sh_ne _ _ _ _ hκ]
    have n : PosLink (te (x, ν)) := ne ▸ hp1
    have sub : (⟨xl ((x, 0, ν) : Plq L), hp⟩ : Pl L) = ⟨(shift x 0 1, ν), hp1⟩ := Subtype.ext e
    have g1 : gl c x = c ⟨(x, 0), c1⟩ := by
      unfold gl; rw [dif_pos c1, if_pos h]
    have g2 : gl c (shift x ν 1) = c ⟨(shift x ν 1, 0), c2⟩ := by
      unfold gl; rw [dif_pos c2, if_pos (by rw [tν]; exact h)]
    unfold plaquette
    rw [Ph_cross hL c a b _ c1, Ph_pos hL c a b _ hp1, Ph_cross hL c a b _ c2, Ph_neg hL c a b _ n, sub, g1, g2]
    have : (⟨te (x, ν), n⟩ : Pl L) = ⟨(shift x 0 1, ν), hp1⟩ := Subtype.ext ne
    rw [this]
    unfold iv; rw [if_neg hν]
  · have hM : (x 0).val = (L + 1) / 2 := ht.resolve_left h
    have e : xl ((x, 0, ν) : Plq L) = (x, ν) := if_neg h
    have hp1 : PosLink (x, ν) := e ▸ hp
    have ne : te (shift x 0 1, ν) = (x, ν) := by
      simp only [te, if_neg hν]
      refine Prod.ext ?_ rfl
      funext κ
      show siteRefl (shift x 0 1) κ = x κ
      by_cases hκ : κ = 0
      · subst hκ
        rw [sr0, sh_same]
        have : x 0 + x 0 = 0 := by
          have two : (x 0).val + (x 0).val = L + 1 := by
            obtain ⟨m, hm⟩ := hL; omega
          rw [← ZMod.natCast_zmod_val (x 0), ← Nat.cast_add, two, ZMod.natCast_self]
        rw [Int.cast_one]
        have : -(x 0) = x 0 := neg_eq_of_add_eq_zero_left this
        calc 1 - (x 0 + 1) = -(x 0) := by ring
          _ = x 0 := this
      · rw [sr_ne _ _ hκ, sh_ne _ _ _ _ hκ]
    have n : PosLink (te (shift x 0 1, ν)) := ne ▸ hp1
    have sub : (⟨xl ((x, 0, ν) : Plq L), hp⟩ : Pl L) = ⟨(x, ν), hp1⟩ := Subtype.ext e
    have g1 : gl c x = (c ⟨(x, 0), c1⟩)⁻¹ := by
      unfold gl; rw [dif_pos c1, if_neg h]
    have g2 : gl c (shift x ν 1) = (c ⟨(shift x ν 1, 0), c2⟩)⁻¹ := by
      unfold gl; rw [dif_pos c2, if_neg (by rw [tν]; exact h)]
    unfold plaquette
    rw [Ph_cross hL c a b _ c1, Ph_neg hL c a b _ n, Ph_cross hL c a b _ c2, Ph_pos hL c a b _ hp1, sub, g1, g2]
    have : (⟨te (shift x 0 1, ν), n⟩ : Pl L) = ⟨(x, ν), hp1⟩ := Subtype.ext ne
    rw [this]
    unfold iv; rw [if_neg hν]
    rw [← reTr_inv]
    have : (c ⟨(x, 0), c1⟩ * b ⟨(x, ν), hp1⟩ * (c ⟨(shift x ν 1, 0), c2⟩)⁻¹ * (a ⟨(x, ν), hp1⟩)⁻¹)⁻¹
        = (c ⟨(x, 0), c1⟩) * ((c ⟨(x, 0), c1⟩)⁻¹ * a ⟨(x, ν), hp1⟩ * ((c ⟨(shift x ν 1, 0), c2⟩)⁻¹)⁻¹
            * (b ⟨(x, ν), hp1⟩)⁻¹) * (c ⟨(x, 0), c1⟩)⁻¹ := by
      group
    rw [this, reTr_conj]

/-! ### the pairing -/

theorem reTr_pair (V W : SU N) : reTr (V * W⁻¹) = (N : ℝ)⁻¹ * ∑ q : Fin N × Fin N × Bool,
    (if q.2.2 then ((V : Matrix (Fin N) (Fin N) ℂ) q.1 q.2.1).re * ((W : Matrix (Fin N) (Fin N) ℂ) q.1 q.2.1).re
      else ((V : Matrix (Fin N) (Fin N) ℂ) q.1 q.2.1).im * ((W : Matrix (Fin N) (Fin N) ℂ) q.1 q.2.1).im) := by
  unfold reTr
  rw [div_eq_inv_mul]
  congr 1
  have : ((V * W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)
      = (V : Matrix (Fin N) (Fin N) ℂ) * star (W : Matrix (Fin N) (Fin N) ℂ) := rfl
  rw [this, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, Fintype.sum_prod_type]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Fintype.sum_bool, Matrix.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

theorem entry_bound (V : SU N) (i j : Fin N) : ‖(V : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.mp V.2).1 i j

theorem reTr_cont : Continuous (reTr : SU N → ℝ) := by
  unfold reTr
  exact (Complex.continuous_re.comp (continuous_subtype_val.matrix_trace)).div_const _

theorem plaq_cont (p : Plq L) : Continuous (fun U : Cfg N L => plaquette U p.1 p.2.1 p.2.2) := by
  have c : ∀ l : Link L, Continuous (fun U : Cfg N L => U l) := fun l => continuous_apply l
  exact (((c (p.1, p.2.1)).mul (c (shift p.1 p.2.1 1, p.2.2))).mul (c (shift p.1 p.2.2 1, p.2.1)).inv).mul
    (c (p.1, p.2.2)).inv

theorem trp_cont (p : Plq L) : Continuous (fun U : Cfg N L => reTr (plaquette U p.1 p.2.1 p.2.2)) :=
  reTr_cont.comp (plaq_cont p)

theorem act_cont (p : Plq L) : Continuous (act (N := N) p) := continuous_const.sub (trp_cont p)

theorem reTr_le (hN : 0 < N) (g : SU N) : |reTr g| ≤ 1 := by
  have h1 : |((g : Matrix (Fin N) (Fin N) ℂ).trace).re| ≤ N := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ i, ‖Matrix.diag (g : Matrix (Fin N) (Fin N) ℂ) i‖ ≤ ∑ _i : Fin N, (1:ℝ) :=
          sum_le_sum (fun i _ => entry_bound g i i)
      _ = N := by simp
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  unfold reTr
  rw [abs_div, abs_of_pos hN', div_le_one hN']
  exact h1

theorem act_bounds (hN : 0 < N) (p : Plq L) (U : Cfg N L) : 0 ≤ act p U ∧ act p U ≤ 2 := by
  have h := abs_le.mp (reTr_le hN (plaquette U p.1 p.2.1 p.2.2))
  unfold act
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem action_eq' (β : ℝ) (U : Cfg N L) : wilsonAction β U = β * ∑ p ∈ Bs L, act p U := by
  have e : ∑ x : Site L, plaqDensity U x = ∑ p ∈ Bs L, act p U := by
    unfold Bs plaqDensity
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl (fun x _ => ?_)
    rw [Fintype.sum_prod_type]
    rfl
  exact congrArg (fun y : ℝ => β * y) e

end CL.LR

open YangMills CL.LR in
set_option maxHeartbeats 800000 in
theorem solution
    (N : ℕ) (hN : 2 ≤ N) [MeasurableSpace (SU N)] [BorelSpace (SU N)]
    (μG : Measure (SU N)) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant]
    [μG.IsMulRightInvariant] [μG.IsInvInvariant]
    (L : ℕ) (hL : 2 ∣ (L + 1)) (β : ℝ) (hβ : 0 ≤ β)
    (m : ℕ) (F : Fin m → (Cfg N L → ℝ)) (hF : ∀ j, PosObs (F j)) (c : Fin m → ℝ) :
    0 ≤ ∑ j : Fin m, ∑ l : Fin m,
      c j * c l * wilsonExp L μG β (fun U => F j (cfgRefl U) * F l U) := by
  have hN0 : 0 < N := by omega
  set μC := Measure.pi (fun _ : Cl L => μG) with hμC
  set μP := Measure.pi (fun _ : Pl L => μG) with hμP
  set one : Pl L → SU N := fun _ => 1 with hone
  set oc : Cl L → SU N := fun _ => 1 with hoc
  set f : Fin m → (Pl L → SU N) → ℝ := fun j a => F j (Ph hL oc a one) with hf
  have Fa : ∀ j c' a b, F j (Ph hL c' a b) = f j a := by
    intro j c' a b
    simp only [hf]
    exact hF j _ _ (fun l hl => by rw [Ph_pos hL c' a b l hl, Ph_pos hL oc a one l hl])
  have Fr : ∀ j c' a b, F j (cfgRefl (Ph hL c' a b)) = f j b := by
    intro j c' a b
    rw [refl_Ph]
    exact Fa j _ _ _
  -- the weight in coordinates
  set w : (Pl L → SU N) → ℝ := fun a => Real.exp (-(β * Sp (Ph hL oc a one))) with hw
  set cp : Finset (Plq L) := (Bs L).filter Pc with hcp
  set E : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) → ℝ := fun q =>
    Real.exp (β * ∑ p ∈ cp, reTr (plaquette (Ph hL q.1 q.2.1 q.2.2) p.1 p.2.1 p.2.2)) with hE
  set K0 : ℝ := Real.exp (-(β * cp.card)) with hK0
  have weight : ∀ c' a b, Real.exp (-wilsonAction β (Ph hL c' a b)) = K0 * (w a * w b * E (c', a, b)) := by
    intro c' a b
    have sa : Sp (Ph hL c' a b) = Sp (Ph hL oc a one) :=
      Sp_local _ _ (fun l hl => by rw [Ph_pos hL c' a b l hl, Ph_pos hL oc a one l hl])
    have sb : Sp (cfgRefl (Ph hL c' a b)) = Sp (Ph hL oc b one) := by
      rw [refl_Ph]
      exact Sp_local _ _ (fun l hl => by rw [Ph_pos hL _ b a l hl, Ph_pos hL oc b one l hl])
    have sc : Sc (Ph hL c' a b) = cp.card - ∑ p ∈ cp, reTr (plaquette (Ph hL c' a b) p.1 p.2.1 p.2.2) := by
      unfold Sc act
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
    simp only [hK0, hw, hE]
    rw [action_split hL, sa, sb, sc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  -- bounds and measurability
  have actm : ∀ p : Plq L, Measurable (act (N := N) p) := fun p => (act_cont p).measurable
  have Spc : Continuous (Sp (N := N) (L := L)) := by
    unfold Sp; exact continuous_finsetSum _ (fun p _ => act_cont p)
  have Acont : Continuous (fun U : Cfg N L => Real.exp (-wilsonAction β U)) := by
    have : (fun U : Cfg N L => Real.exp (-wilsonAction β U))
        = fun U => Real.exp (-(β * ∑ p ∈ Bs L, act p U)) := by
      funext U; rw [action_eq']
    rw [this]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ (fun p _ => act_cont p))).neg
  set hi : ℝ := 1 with hhi
  set lo : ℝ := Real.exp (-(β * (2 * (Bs L).card))) with hlo
  have lo0 : 0 < lo := Real.exp_pos _
  have sum0 : ∀ U : Cfg N L, 0 ≤ ∑ p ∈ Bs L, act p U := fun U => sum_nonneg (fun p _ => (act_bounds hN0 p U).1)
  have sum2 : ∀ U : Cfg N L, ∑ p ∈ Bs L, act p U ≤ 2 * (Bs L).card := fun U =>
    (sum_le_card_nsmul _ _ 2 (fun p _ => (act_bounds hN0 p U).2)).trans (le_of_eq (by rw [nsmul_eq_mul, mul_comm]))
  have up : ∀ U : Cfg N L, Real.exp (-wilsonAction β U) ≤ hi := fun U => by
    rw [action_eq', hhi]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ (sum0 U)))
  have dn : ∀ U : Cfg N L, lo ≤ Real.exp (-wilsonAction β U) := fun U => by
    rw [action_eq', hlo]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (sum2 U) hβ))
  set μ := Measure.pi (fun _ : Link L => μG) with hμ
  set Z : ℝ := ∫ U, Real.exp (-wilsonAction β U) ∂μ with hZ
  have Ai : Integrable (fun U : Cfg N L => Real.exp (-wilsonAction β U)) μ :=
    Integrable.of_bound Acont.measurable.aestronglyMeasurable hi (ae_of_all _ (fun U => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact up U))
  have Zpos : 0 < Z := by
    have := integral_mono (integrable_const lo) Ai dn
    rw [integral_const, probReal_univ, one_smul] at this
    exact lt_of_lt_of_le lo0 this
  -- change of coordinates
  set ν3 := μC.prod (μP.prod μP) with hν3
  have mp : MeasurePreserving (fun q : (Cl L → SU N) × (Pl L → SU N) × (Pl L → SU N) => Ph hL q.1 q.2.1 q.2.2) ν3 μ :=
    Ph_mp hL μG
  set W : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) → ℝ := fun q =>
    Real.exp (-wilsonAction β (Ph hL q.1 q.2.1 q.2.2)) with hW
  have Wm : Measurable W := Acont.measurable.comp (Ph_meas hL)
  have mpe : MeasurableEmbedding (fun x : ℝ => x) := MeasurableEmbedding.id
  -- integrability of products of the two sides
  set g : Fin m → Fin m → (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) → ℝ := fun j l q =>
    f j q.2.2 * f l q.2.1 with hg
  have gW : ∀ j l, Integrable (fun q => g j l q * W q) ν3 ↔ Integrable (g j l) ν3 := by
    intro j l
    constructor
    · intro h
      have := h.bdd_mul (f := fun q => (W q)⁻¹) Wm.inv.aestronglyMeasurable (c := lo⁻¹) (ae_of_all _ (fun q => by
        have p : 0 < W q := Real.exp_pos _
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p)]
        exact inv_anti₀ lo0 (dn _)))
      refine this.congr (ae_of_all _ (fun q => ?_))
      have p : W q ≠ 0 := (Real.exp_pos _).ne'
      simp only
      field_simp
    · intro h
      have := h.bdd_mul (f := W) Wm.aestronglyMeasurable (c := hi) (ae_of_all _ (fun q => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact up _))
      exact this.congr (ae_of_all _ (fun q => mul_comm _ _))
  set Nm : Fin m → Fin m → ℝ := fun j l => ∫ q, g j l q * W q ∂ν3 with hNm
  have ex : ∀ j l, wilsonExp L μG β (fun U => F j (cfgRefl U) * F l U) = Nm j l / Z := by
    intro j l
    unfold wilsonExp
    refine congrArg (· / Z) ?_
    have pt : ∀ q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)),
        (fun U => F j (cfgRefl U) * F l U * Real.exp (-wilsonAction β U)) (Ph hL q.1 q.2.1 q.2.2) = g j l q * W q := by
      intro q
      simp only [hg, hW, Fr, Fa]
    show ∫ U, F j (cfgRefl U) * F l U * Real.exp (-wilsonAction β U) ∂μ = ∫ q, g j l q * W q ∂ν3
    -- the change of variables, valid for every function since the coordinates form a measurable equivalence
    have inv : ∀ U : Cfg N L, Ph hL (fun k => U k.1) (fun p => U p.1) (fun p => iv p.1.2 (U (te p.1))) = U := by
      intro U
      funext e
      rcases classes hL e with h | h | h
      · rw [Ph_cross hL _ _ _ e h]
      · rw [Ph_pos hL _ _ _ e h]
      · rw [Ph_neg hL _ _ _ e h]
        show iv e.2 (iv (te e).2 (U (te (te e)))) = U e
        rw [te_te, te_dir, iv_iv]
    have inv' : ∀ q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)),
        ((fun k : Cl L => Ph hL q.1 q.2.1 q.2.2 k.1), (fun p : Pl L => Ph hL q.1 q.2.1 q.2.2 p.1),
          (fun p : Pl L => iv p.1.2 (Ph hL q.1 q.2.1 q.2.2 (te p.1)))) = q := by
      rintro ⟨c', a, b⟩
      refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
      · exact Ph_cross hL c' a b k.1 k.2
      · exact Ph_pos hL c' a b p.1 p.2
      · have h : PosLink (te (te p.1)) := by rw [te_te]; exact p.2
        show iv p.1.2 (Ph hL c' a b (te p.1)) = b p
        rw [Ph_neg hL c' a b (te p.1) h, te_dir, iv_iv]
        exact congrArg b (Subtype.ext (te_te p.1))
    let eqv : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) ≃ᵐ Cfg N L :=
      { toFun := fun q => Ph hL q.1 q.2.1 q.2.2
        invFun := fun U => (fun k => U k.1, fun p => U p.1, fun p => iv p.1.2 (U (te p.1)))
        left_inv := inv'
        right_inv := inv
        measurable_toFun := Ph_meas hL
        measurable_invFun := by
          refine (measurable_pi_lambda _ (fun k => measurable_pi_apply _)).prodMk
            ((measurable_pi_lambda _ (fun p => measurable_pi_apply _)).prodMk
              (measurable_pi_lambda _ (fun p => ?_)))
          unfold iv
          split
          · exact (measurable_pi_apply _).inv
          · exact measurable_pi_apply _ }
    have mpq : MeasurePreserving eqv ν3 μ := mp
    rw [← mpq.integral_comp' (fun U => F j (cfgRefl U) * F l U * Real.exp (-wilsonAction β U))]
    exact integral_congr_ae (ae_of_all _ pt)
  -- observables that are not integrable contribute nothing
  set J : Fin m → Prop := fun j => Integrable (f j) μP with hJ
  have swp : ∀ j l, Integrable (g j l) ν3 → Integrable (fun z : (Pl L → SU N) × (Pl L → SU N) => f j z.2 * f l z.1)
      (μP.prod μP) := by
    intro j l h
    have : Integrable (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) => f j q.2.2 * f l q.2.1)
        (μC.prod (μP.prod μP)) := h
    obtain ⟨c', hc'⟩ := this.prod_right_ae.exists
    exact hc'
  have zero : ∀ j l, ¬ (J j ∧ J l) → Nm j l = 0 := by
    intro j l hn
    by_cases hi' : Integrable (fun q => g j l q * W q) ν3
    swap
    · exact integral_undef hi'
    have p := swp j l ((gW j l).mp hi')
    have az : f j =ᵐ[μP] 0 ∨ f l =ᵐ[μP] 0 := by
      by_contra hc
      rw [not_or] at hc
      refine hn ⟨?_, ?_⟩
      · obtain ⟨a, ha, hne⟩ : ∃ a, Integrable (fun b => f j b * f l a) μP ∧ f l a ≠ 0 := by
          have h1 := p.prod_right_ae
          by_contra hx
          refine hc.2 (h1.mono (fun a ha => ?_))
          by_contra hne
          exact hx ⟨a, ha, hne⟩
        refine (ha.mul_const (f l a)⁻¹).congr (ae_of_all _ (fun b => ?_))
        simp only
        rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      · obtain ⟨b, hb, hne⟩ : ∃ b, Integrable (fun a => f j b * f l a) μP ∧ f j b ≠ 0 := by
          have h1 := p.prod_left_ae
          by_contra hx
          refine hc.1 (h1.mono (fun b hb => ?_))
          by_contra hne
          exact hx ⟨b, hb, hne⟩
        refine (hb.const_mul (f j b)⁻¹).congr (ae_of_all _ (fun a => ?_))
        simp only
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    have g0 : g j l =ᵐ[ν3] 0 := by
      have q2 : Measure.QuasiMeasurePreserving
          (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) => q.2.2) ν3 μP :=
        Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd
      have q1 : Measure.QuasiMeasurePreserving
          (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) => q.2.1) ν3 μP :=
        Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd
      rcases az with h | h
      · filter_upwards [q2.ae h] with q hq
        simp only [hg, Pi.zero_apply] at hq ⊢
        rw [hq, zero_mul]
      · filter_upwards [q1.ae h] with q hq
        simp only [hg, Pi.zero_apply] at hq ⊢
        rw [hq, mul_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [g0] with q hq
    simp only [Pi.zero_apply] at hq ⊢
    rw [hq, zero_mul]
  classical
  set f' : Fin m → (Pl L → SU N) → ℝ := fun j => if J j then f j else 0 with hf'
  have f'i : ∀ j, Integrable (f' j) μP := by
    intro j
    simp only [hf']
    split
    · assumption
    · exact integrable_zero _ _ _
  set H : (Pl L → SU N) → ℝ := fun a => (∑ j, c j * f' j a) * w a with hH
  have wm : Measurable w := by
    have d : Measurable (fun a : Pl L → SU N => Ph hL oc a one) :=
      Ph_meas' hL _ _ _ measurable_const measurable_id measurable_const
    exact Real.measurable_exp.comp (((Spc.measurable.comp d).const_mul β).neg)
  have wb : ∀ a, ‖w a‖ ≤ 1 := fun a => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hβ ?_))
    exact sum_nonneg (fun p _ => (act_bounds hN0 p _).1)
  have Hi : Integrable H μP := by
    have s : Integrable (fun a => ∑ j, c j * f' j a) μP := integrable_finsetSum _ (fun j _ => (f'i j).const_mul _)
    have := s.bdd_mul (f := w) wm.aestronglyMeasurable (ae_of_all _ wb)
    exact this.congr (ae_of_all _ (fun a => mul_comm _ _))
  have Em : Measurable E := by
    have : Measurable (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) =>
        ∑ p ∈ cp, reTr (plaquette (Ph hL q.1 q.2.1 q.2.2) p.1 p.2.1 p.2.2)) := by
      refine Finset.measurable_sum _ (fun p _ => ?_)
      exact (trp_cont p).measurable.comp (Ph_meas hL)
    exact Real.measurable_exp.comp (this.const_mul β)
  have Eb : ∀ q, ‖E q‖ ≤ Real.exp (β * cp.card) := by
    intro q
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hβ)
    refine (sum_le_card_nsmul _ _ 1 (fun p _ => (le_abs_self _).trans (reTr_le hN0 _))).trans (by simp)
  have HHi : Integrable (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) => H q.2.1 * H q.2.2 * E q) ν3 := by
    have a : Integrable (fun z : (Pl L → SU N) × (Pl L → SU N) => H z.1 * H z.2) (μP.prod μP) := Hi.mul_prod Hi
    have b : Integrable (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) => H q.2.1 * H q.2.2) ν3 :=
      a.comp_snd μC
    have := b.bdd_mul (f := E) Em.aestronglyMeasurable (ae_of_all _ Eb)
    exact this.congr (ae_of_all _ (fun q => mul_comm _ _))
  have tot : ∑ j, ∑ l, c j * c l * Nm j l = K0 * ∫ q, H q.2.1 * H q.2.2 * E q ∂ν3 := by
    set g' : Fin m → Fin m → (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) → ℝ := fun j l q =>
      f' j q.2.2 * f' l q.2.1 with hg'
    have g'i : ∀ j l, Integrable (fun q => g' j l q * W q) ν3 := by
      intro j l
      have a : Integrable (fun z : (Pl L → SU N) × (Pl L → SU N) => f' l z.1 * f' j z.2) (μP.prod μP) :=
        (f'i l).mul_prod (f'i j)
      have b : Integrable (fun q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) => f' l q.2.1 * f' j q.2.2) ν3 :=
        a.comp_snd μC
      have := b.bdd_mul (f := W) Wm.aestronglyMeasurable (c := hi) (ae_of_all _ (fun q => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact up _))
      refine this.congr (ae_of_all _ (fun q => ?_))
      simp only [hg']; ring
    have n' : ∀ j l, c j * c l * Nm j l = c j * c l * ∫ q, g' j l q * W q ∂ν3 := by
      intro j l
      by_cases h : J j ∧ J l
      · congr 1
        simp only [hNm, hg, hg', hf', if_pos h.1, if_pos h.2]
      · rw [zero j l h]
        have : (fun q => g' j l q * W q) = fun _ => 0 := by
          funext q
          simp only [hg', hf']
          rcases not_and_or.mp h with h | h <;> simp [h]
        rw [this, integral_zero]
    simp only [n']
    have e : ∀ q : (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)),
        K0 * (H q.2.1 * H q.2.2 * E q) = ∑ j, ∑ l, c j * c l * (g' j l q * W q) := by
      intro q
      have wq : W q = K0 * (w q.2.1 * w q.2.2 * E q) := weight q.1 q.2.1 q.2.2
      simp only [hH, hg', wq]
      have : (∑ j, c j * f' j q.2.1) * (∑ l, c l * f' l q.2.2)
          = ∑ j, ∑ l, c j * c l * (f' j q.2.2 * f' l q.2.1) := by
        rw [mul_comm, sum_mul_sum]
        exact sum_congr rfl (fun j _ => sum_congr rfl (fun l _ => by ring))
      calc K0 * ((∑ j, c j * f' j q.2.1) * w q.2.1 * ((∑ j, c j * f' j q.2.2) * w q.2.2) * E q)
          = ((∑ j, c j * f' j q.2.1) * (∑ l, c l * f' l q.2.2)) * (K0 * (w q.2.1 * w q.2.2 * E q)) := by ring
        _ = _ := by
          rw [this, sum_mul]
          refine sum_congr rfl (fun j _ => ?_)
          rw [sum_mul]
          exact sum_congr rfl (fun l _ => by ring)
    rw [← integral_const_mul]
    simp_rw [e]
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => (g'i j l).const_mul _))]
    refine sum_congr rfl (fun j _ => ?_)
    rw [integral_finsetSum _ (fun l _ => (g'i j l).const_mul _)]
    exact sum_congr rfl (fun l _ => (integral_const_mul _ _).symm)
  -- the crossing links written as `u⁻¹ v`
  set sg : (Cl L → SU N) → (Cl L → SU N) := fun c' k => if (k.1.1 0).val = 0 then c' k else (c' k)⁻¹ with hsg
  have sgmp : MeasurePreserving sg μC μC := by
    refine measurePreserving_pi (fun _ : Cl L => μG) (fun _ : Cl L => μG)
      (f := fun (k : Cl L) (x : SU N) => if (k.1.1 0).val = 0 then x else x⁻¹) (fun k => ?_)
    split
    · exact MeasurePreserving.id _
    · exact Measure.measurePreserving_inv μG
  set Y := (Pl L → SU N) × (Cl L → SU N)
  set νY := μP.prod μC with hνY
  set T : ((Pl L → SU N) × (Cl L → SU N)) × ((Pl L → SU N) × (Cl L → SU N))
      → (Cl L → SU N) × ((Pl L → SU N) × (Pl L → SU N)) :=
    fun z => (sg (z.2.2⁻¹ * z.1.2), (z.1.1, z.2.1)) with hT
  have Tmp : MeasurePreserving T (νY.prod νY) ν3 := CL.K.sub_mp μP μC sg sgmp
  -- each crossing plaquette pairs the same function of the two sides
  have hp : ∀ p ∈ cp, Pc p ∧ p.2.1 < p.2.2 := fun p hp =>
    ⟨(mem_filter.mp hp).2, (mem_filter.mp (mem_filter.mp hp).1).2⟩
  set Vp : {p // p ∈ cp} → Y → SU N := fun p y =>
    gl (sg y.2) p.1.1 * y.1 ⟨xl p.1, xl_pos hL p.1 (hp p.1 p.2).1 (hp p.1 p.2).2⟩
      * (gl (sg y.2) (shift p.1.1 p.1.2.2 1))⁻¹ with hVp
  have gmul : ∀ (u v : Cl L → SU N) (y : Site L), cross (y, (0 : Fin 4)) →
      gl (sg (u⁻¹ * v)) y = (gl (sg u) y)⁻¹ * gl (sg v) y := by
    intro u v y h
    have k : ∀ x : Cl L → SU N, gl (sg x) y = x ⟨(y, 0), h⟩ := by
      intro x
      unfold gl
      rw [dif_pos h]
      simp only [hsg]
      split
      · rfl
      · rw [inv_inv]
    rw [k, k, k]
    rfl
  set φ : {p // p ∈ cp} × (Fin N × Fin N × Bool) → Y → ℝ := fun q y =>
    if q.2.2.2 then ((Vp q.1 y : Matrix (Fin N) (Fin N) ℂ) q.2.1 q.2.2.1).re
    else ((Vp q.1 y : Matrix (Fin N) (Fin N) ℂ) q.2.1 q.2.2.1).im with hφ
  have key : ∀ z : Y × Y, E (T z) = Real.exp ((β / N) * ∑ q, φ q z.1 * φ q z.2) := by
    intro z
    simp only [hE, hT]
    congr 1
    rw [← sum_coe_sort cp, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl (fun p _ => ?_)
    have h := hp p.1 p.2
    have c1 : cross (p.1.1, (0 : Fin 4)) := ⟨rfl, h.1.2⟩
    have c2 : cross (shift p.1.1 p.1.2.2 1, (0 : Fin 4)) := ⟨rfl, by
      simpa only [sh_ne _ _ _ _ (Ne.symm (lt_ne h.2))] using h.1.2⟩
    rw [cross_plaq hL _ _ _ p.1 h.1 h.2, gmul _ _ _ c1, gmul _ _ _ c2]
    set u1 := gl (sg z.2.2) p.1.1
    set u2 := gl (sg z.2.2) (shift p.1.1 p.1.2.2 1)
    set v1 := gl (sg z.1.2) p.1.1
    set v2 := gl (sg z.1.2) (shift p.1.1 p.1.2.2 1)
    set a := z.1.1 ⟨xl p.1, xl_pos hL p.1 h.1 h.2⟩ with ha
    set b := z.2.1 ⟨xl p.1, xl_pos hL p.1 h.1 h.2⟩ with hb
    have re : u1⁻¹ * v1 * a * (u2⁻¹ * v2)⁻¹ * b⁻¹ = u1⁻¹ * ((v1 * a * v2⁻¹) * (u1 * b * u2⁻¹)⁻¹) * (u1⁻¹)⁻¹ := by
      group
    rw [re, reTr_conj, reTr_pair]
    have e1 : Vp p z.1 = v1 * a * v2⁻¹ := rfl
    have e2 : Vp p z.2 = u1 * b * u2⁻¹ := rfl
    congr 1
    refine sum_congr rfl (fun q _ => ?_)
    simp only [hφ, e1, e2]
    split <;> rfl
  have glm : ∀ y : Site L, Measurable (fun x : Cl L → SU N => gl (sg x) y) := by
    intro y
    have m : ∀ k : Cl L, Measurable (fun x : Cl L → SU N => sg x k) := fun k =>
      (measurable_pi_apply k).comp sgmp.measurable
    by_cases h : cross (y, (0 : Fin 4))
    · by_cases h0 : (y 0).val = 0
      · have e : (fun x : Cl L → SU N => gl (sg x) y) = fun x => sg x ⟨(y, 0), h⟩ := by
          funext x; unfold gl; rw [dif_pos h, if_pos h0]
        rw [e]; exact m _
      · have e : (fun x : Cl L → SU N => gl (sg x) y) = fun x => (sg x ⟨(y, 0), h⟩)⁻¹ := by
          funext x; unfold gl; rw [dif_pos h, if_neg h0]
        rw [e]; exact (m _).inv
    · have e : (fun x : Cl L → SU N => gl (sg x) y) = fun _ => 1 := by
        funext x; unfold gl; rw [dif_neg h]
      rw [e]; exact measurable_const
  have Vm : ∀ p, Measurable (Vp p) := fun p =>
    (((glm _).comp measurable_snd).mul ((measurable_pi_apply _).comp measurable_fst)).mul
      ((glm _).comp measurable_snd).inv
  have φm : ∀ q, Measurable (φ q) := by
    intro q
    have c1 : Continuous (fun x : SU N => (x : Matrix (Fin N) (Fin N) ℂ) q.2.1 q.2.2.1) :=
      continuous_subtype_val.matrix_elem _ _
    have m := c1.measurable.comp (Vm q.1)
    simp only [hφ]
    split
    · exact Complex.measurable_re.comp m
    · exact Complex.measurable_im.comp m
  have φb : ∀ q y, |φ q y| ≤ 1 := by
    intro q y
    simp only [hφ]
    split
    · exact (Complex.abs_re_le_norm _).trans (entry_bound _ _ _)
    · exact (Complex.abs_im_le_norm _).trans (entry_bound _ _ _)
  have HYi : Integrable (fun y : Y => H y.1) νY := Hi.comp_fst μC
  have pos := CL.K.exp_kernel νY (fun y : Y => H y.1) HYi φ φm 1 φb (β / N) (div_nonneg hβ (Nat.cast_nonneg _))
  have chg : ∫ q, H q.2.1 * H q.2.2 * E q ∂ν3
      = ∫ z : Y × Y, H z.1.1 * H z.2.1 * Real.exp ((β / N) * ∑ q, φ q z.1 * φ q z.2) ∂(νY.prod νY) := by
    have am : AEStronglyMeasurable (fun q => H q.2.1 * H q.2.2 * E q) (Measure.map T (νY.prod νY)) := by
      rw [Tmp.map_eq]; exact HHi.aestronglyMeasurable
    rw [← Tmp.map_eq, integral_map Tmp.measurable.aemeasurable am]
    exact integral_congr_ae (ae_of_all _ (fun z => by simp only [key]; rfl))
  have fin : ∑ j : Fin m, ∑ l : Fin m, c j * c l * wilsonExp L μG β (fun U => F j (cfgRefl U) * F l U)
      = (∑ j, ∑ l, c j * c l * Nm j l) / Z := by
    rw [sum_div]
    refine sum_congr rfl (fun j _ => ?_)
    rw [sum_div]
    exact sum_congr rfl (fun l _ => by rw [ex, mul_div_assoc])
  rw [fin, tot, chg]
  exact div_nonneg (mul_nonneg (Real.exp_pos _).le pos) Zpos.le

