-- Prove2me | solution 1 for StationaryBipMatching.subset_availability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:57:40.162371+00:00
-- url     : https://prove2.me/submissions/e5b38f0d-4961-4e70-b16a-3938899ae031

import Definitions.hex_ba.hex_8f.Def_DynStochMatching_Reward_Compatibility
import Definitions.hex_4a.hex_c5.Def_DynStochMatching_Reward_Counts
import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

/- The canonical marked-arrival, compensation, and finite-horizon matching-count lemmas
below are reused from the verified Prove2Me solution of DynStochMatching.Reward.theorem_2,
Apache-2.0. The projection to the present bipartite-asymmetric market follows Appendix C.1. -/

namespace DynCore
abbrev State (n : ℕ) := Fin n → ℕ
end DynCore
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section


abbrev Seed := ℕ × ℕ
abbrev unitLaw := expMeasure 1
instance unit_prob : IsProbabilityMeasure unitLaw := isProbabilityMeasure_expMeasure (by norm_num)
instance seed_prob : IsProbabilityMeasure seedLaw := by unfold seedLaw;infer_instance

def setAt (i : Seed) (ω : RandomSeeds) (x : ℝ) := Function.update ω i x

@[fun_prop] lemma measurable_setAt (i : Seed) :
    Measurable (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases e : j=i
  · simp [setAt,e]
    exact measurable_snd
  simp [setAt,Function.update_of_ne e]
  fun_prop

lemma pres_setAt (i : Seed) :
    MeasurePreserving (fun p : RandomSeeds × ℝ => setAt i p.1 p.2)
      (seedLaw.prod unitLaw) seedLaw := by
  refine ⟨measurable_setAt i, Measure.eq_infinitePi (fun _ : Seed => unitLaw) ?_⟩
  intro s t h
  rw [Measure.map_apply (measurable_setAt i) (MeasurableSet.pi s.countable_toSet fun j hj => h j)]
  have hM (u : Finset Seed) : seedLaw ((u : Set Seed).pi t) = ∏ j ∈ u, unitLaw (t j) :=
    Measure.infinitePi_pi (fun _ : Seed => unitLaw) (fun j _ => h j)
  by_cases hi : i ∈ s
  · have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        ((s.erase i : Finset Seed) : Set Seed).pi t ×ˢ t i := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · intro hp
        exact ⟨fun j hj => by simpa [setAt,Function.update_of_ne hj.1] using hp j hj.2,
          by simpa [setAt] using hp i hi⟩
      · rintro ⟨ha, hb⟩ j hj
        by_cases e : j = i
        · subst j; simpa [setAt] using hb
        · simpa [setAt,Function.update_of_ne e] using ha j ⟨e,hj⟩
    rw [he, Measure.prod_prod, hM, Finset.prod_erase_mul _ _ hi]
  have he : (fun p : RandomSeeds × ℝ => setAt i p.1 p.2) ⁻¹' (s : Set Seed).pi t =
        (s : Set Seed).pi t ×ˢ (Set.univ : Set ℝ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Set.mem_univ, and_true]
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    simp [setAt,Function.update_of_ne (show j ≠ i by rintro rfl;contradiction)]
  rw [he, Measure.prod_prod, hM, measure_univ, mul_one]

lemma tail {x : ℝ} (hx : 0 ≤ x) : unitLaw.real (Set.Ioi x) = Real.exp (-x) := by
  rw [←Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq (by norm_num), if_pos hx, one_mul]
  ring

theorem coin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ((expMeasure 1) {x : ℝ | Real.exp (-x) < u}).toReal = u := by
  rcases hu.eq_or_lt with e|hu
  · subst u
    simp [Real.exp_pos, not_lt_of_ge (Real.exp_pos _).le]
  have h : {x : ℝ | Real.exp (-x) < u} = Set.Ioi (-Real.log u) := by
    ext x; simp only [Set.mem_setOf_eq,Set.mem_Ioi]
    rw [←Real.exp_log hu,Real.log_exp,Real.exp_lt_exp];constructor <;>intro h <;>linarith
  rw [h,←measureReal_def,tail (neg_nonneg.mpr (Real.log_nonpos hu.le hu')),neg_neg,Real.exp_log hu]
lemma cat_spec {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (i : Fin n) {u : ℝ}
    (hu : 0 ≤ u) :
    categorical n p u = some i ↔
      u < ∑ j ∈ Finset.Iic i, p j ∧ ¬u < ∑ j ∈ Finset.Iio i, p j := by
  have he (b : Fin n) : (Finset.univ.filter fun j => j ≤ b) = Finset.Iic b := by ext; simp
  have ha (a b : List (Fin n)) (h : List.finRange n = a ++ i :: b) (j : Fin n) :
      j ∈ a ↔ j < i := by
    have H := List.pairwise_lt_finRange n
    rw [h,List.pairwise_append,List.pairwise_cons] at H
    refine ⟨fun hj => H.2.2 j hj i (by simp),fun hj => ?_⟩
    have hm := List.mem_finRange j
    rw [h,List.mem_append,List.mem_cons] at hm
    exact hm.resolve_right (fun e => hj.not_ge (e.elim Eq.ge fun e' => (H.2.1.1 j e').le))
  simp only [categorical,List.find?_eq_some_iff_append, decide_eq_true_eq, he,
    Bool.not_eq_true',decide_eq_false_iff_not]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,h,hb⟩
    by_cases hi : (Finset.Iio i).Nonempty
    · let j := (Finset.Iio i).max' hi
      have hj : j < i := Finset.mem_Iio.mp (Finset.max'_mem _ hi)
      have h' : Finset.Iio i = Finset.Iic j := by
        ext k
        exact ⟨fun hk => Finset.mem_Iic.mpr (Finset.le_max' _ _ hk),
          fun hk => Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hk) hj)⟩
      rw [h'];exact hb j ((ha a b h j).mpr hj)
    rw [Finset.not_nonempty_iff_eq_empty.mp hi,Finset.sum_empty]; exact hu.not_gt
  · intro h
    obtain ⟨a,b,e⟩ := List.append_of_mem (List.mem_finRange i)
    refine ⟨a,b,e, fun j hj hlt => h (lt_of_lt_of_le hlt ?_)⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt ((ha a b e j).mp hj)))
      (fun k _ _ => hp k)

theorem cat_prob {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (i : Fin n) :
    ((expMeasure 1) {x : ℝ | categorical n p (Real.exp (-x)) = some i}).toReal = p i := by
  let L (s : Finset (Fin n)) := {x : ℝ | Real.exp (-x) < ∑ j ∈ s, p j}
  have hL (s : Finset (Fin n)) : unitLaw.real (L s) = ∑ j ∈ s, p j :=
    coin (Finset.sum_nonneg fun j _ => hp j)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        fun j _ _ => hp j).trans hs.le)
  have e : {x : ℝ | categorical n p (Real.exp (-x)) = some i} =
      L (Finset.Iic i) \ L (Finset.Iio i) := by
    ext x;exact cat_spec hp i (Real.exp_pos _).le
  have hsub : L (Finset.Iio i) ⊆ L (Finset.Iic i) := fun _ hx =>
    lt_of_lt_of_le hx (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Iio_subset_Iic_self) (fun j _ _ => hp j))
  rw [e, ←measureReal_def, measureReal_diff hsub
    (measurableSet_lt (by fun_prop) measurable_const),hL,hL,Finset.Iic_eq_cons_Iio,
    Finset.sum_cons,add_sub_cancel_right]

lemma pos_seed : ∀ᵐ x ∂unitLaw, 0 < x := by
  rw [ae_iff_prob_eq_one (show Measurable (fun x : ℝ => 0 < x) by fun_prop)]
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (tail (x:=0) le_rfl).trans (by simp)

lemma pos_all : ∀ᵐ ω ∂seedLaw, ∀ i, 0 < ω i := by
  rw [ae_all_iff];intro i
  have h := (pres_setAt i).quasiMeasurePreserving
  have hp : MeasurePreserving (fun ω : RandomSeeds => ω i) seedLaw unitLaw :=
    measurePreserving_eval_infinitePi (fun _ : Seed => unitLaw) i
  exact hp.quasiMeasurePreserving.ae pos_seed
end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

lemma affine_lintegral {r : ℝ} (hr : 0 < r) (a : ℝ)
    {F : ℝ → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (a + x / r)) = ENNReal.ofReal r * ∫⁻ t, F t := by
  have he : Measure.map (fun x : ℝ => a + x / r) volume =
      ENNReal.ofReal r • (volume : Measure ℝ) := by
    simp only [div_eq_mul_inv]
    change Measure.map ((fun x : ℝ => a + x) ∘ fun x => x * r⁻¹) volume = _
    rw [←Measure.map_map (by fun_prop) (by fun_prop),Real.map_volume_mul_right
      (inv_ne_zero hr.ne'),inv_inv,abs_of_pos hr, Measure.map_smul, map_add_left_eq_self]
  rw [←lintegral_map hf (by fun_prop),he,lintegral_smul_measure];rfl

lemma density_meas : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal

lemma ae_ne_const (c : ℝ) : ∀ᵐ x ∂unitLaw, x ≠ c := by
  exact (ae_withDensity_iff density_meas).2 <|
    (show ∀ᵐ x : ℝ, x ≠ c by simp [ae_iff]).mono fun _ hx _ => hx

lemma hazard {r : ℝ} (hr : 0 < r) (a : ℝ) {F : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y → F (a+x/r) y = F (a+x/r) x) :
    (∫⁻ x, F (a+x/r) x ∂unitLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ y, (if a < t ∧ t < a+y/r then F t y else 0) ∂unitLaw := by
  have Hm : Measurable (fun q : ℝ × ℝ =>
      if a < q.1 ∧ q.1 < a+q.2/r then F q.1 q.2 else 0) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have hmp := Measurable.lintegral_prod_right (ν:=unitLaw)
    (f:=fun t y => if a < t ∧ t < a+y/r then F t y else 0) Hm
  have hmf : Measurable (fun x => F (a+x/r) x) :=
    hf.comp (show Measurable fun x : ℝ => (a+x/r,x) by fun_prop)
  rw [←affine_lintegral hr a hmp]
  change (∫⁻ x, F (a+x/r) x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [lintegral_withDensity_eq_lintegral_mul volume density_meas hmf]
  apply lintegral_congr_ae
  filter_upwards [(ae_withDensity_iff (μ := volume) density_meas).mp h,
    (show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff])] with x hx hx0
  simp only [Pi.mul_apply]
  rcases lt_or_gt_of_ne hx0 with hl|hl
  · simp [exponentialPDF_of_neg hl,show ¬a < a+x/r by
       have := div_neg_of_neg_of_pos hl hr;linarith]
  have hx' := hx (by rw [exponentialPDF_of_nonneg hl.le];positivity)
  have he : exponentialPDF 1 x = unitLaw (Set.Ioi x) := by
    rw [exponentialPDF_of_nonneg hl.le, one_mul, one_mul, ←tail hl.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he' : (∫⁻ y, (if x < y then F (a+x/r) x else 0) ∂unitLaw) =
      F (a+x/r) x * unitLaw (Set.Ioi x) := by
    change (∫⁻ y, (Set.Ioi x).indicator (fun _ => F (a+x/r) x) y ∂unitLaw) = _
    rw [lintegral_indicator measurableSet_Ioi, setLIntegral_const]
  rw [he,mul_comm,←he']
  apply lintegral_congr_ae
  filter_upwards [hx'] with y hy
  simp only [add_lt_add_iff_left,div_lt_div_iff_of_pos_right hr, lt_add_iff_pos_right,
    div_pos hl hr, true_and]
  by_cases e : x < y
  · simp [e,hy e]
  simp [e]

lemma refresh (i : Seed) {g : RandomSeeds → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ ω, g ω ∂seedLaw) = ∫⁻ ω, ∫⁻ x, g (setAt i ω x) ∂unitLaw ∂seedLaw := by
  rw [← (pres_setAt i).lintegral_comp hg]
  exact lintegral_prod _ (hg.comp (measurable_setAt i)).aemeasurable

lemma refreshed (i : Seed) {P : RandomSeeds → Prop} (h : ∀ᵐ ω ∂seedLaw, P ω) :
    ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, P (setAt i ω x) :=
  Measure.ae_ae_of_ae_prod ((pres_setAt i).quasiMeasurePreserving.ae h)

lemma compensate (i : Seed) {r : ℝ} (hr : 0 < r)
    {A : RandomSeeds → ℝ} (ha : Measurable A)
    (e : ∀ ω x, A (setAt i ω x) = A ω)
    {F : ℝ → RandomSeeds → ℝ≥0∞} (hf : Measurable (Function.uncurry F))
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ x ∂unitLaw, ∀ᵐ y ∂unitLaw, x < y →
      F (A ω+x/r) (setAt i ω y) = F (A ω+x/r) (setAt i ω x)) :
    (∫⁻ ω, F (A ω+ω i/r) ω ∂seedLaw) =
      ENNReal.ofReal r * ∫⁻ t, ∫⁻ ω, (if A ω < t ∧ t < A ω+ω i/r then F t ω else 0) ∂seedLaw := by
  let f (t : ℝ) (ω : RandomSeeds) :=
    if A ω < t ∧ t < A ω+ω i/r then F t ω else 0
  have mf : Measurable (Function.uncurry f) := by
    exact Measurable.ite (by measurability) hf measurable_const
  have mg : Measurable (fun ω : RandomSeeds => F (A ω+ω i/r) ω) :=
    hf.comp (show Measurable (fun ω : RandomSeeds => (A ω+ω i/r,ω)) by fun_prop)
  have mz : Measurable (fun ω => ∫⁻ t, f t ω) :=
    Measurable.lintegral_prod_right (f:=fun ω t => f t ω) (mf.comp measurable_swap)
  rw [lintegral_lintegral_swap (f:=f) mf.aemeasurable, refresh i mg, refresh i mz,
    ← lintegral_const_mul _ (Measurable.lintegral_prod_right (ν:=unitLaw)
      (f:=fun ω x => ∫⁻ t, f t (setAt i ω x)) (mz.comp (measurable_setAt i)))]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  let g (t y : ℝ) := F t (setAt i ω y)
  have me : Measurable (fun y => setAt i ω y) :=
    (measurable_setAt i).comp (measurable_const.prodMk measurable_id)
  have mg' : Measurable (Function.uncurry g) :=
    hf.comp (measurable_fst.prodMk (me.comp measurable_snd))
  have mf' : Measurable (Function.uncurry fun y t => f t (setAt i ω y)) :=
    mf.comp (measurable_snd.prodMk (me.comp measurable_fst))
  rw [lintegral_lintegral_swap mf'.aemeasurable]
  simpa only [f,g,e,show ∀ v, setAt i ω v i = v by simp [setAt]]
    using hazard hr (A ω) mg' hω

lemma factor (i : Seed) {G : RandomSeeds → ℝ≥0∞} (hg : Measurable G)
    (h : ∀ᵐ ω ∂seedLaw, ∀ᵐ u ∂unitLaw, G (setAt i ω u) = G ω)
    {P : ℝ → Prop} [DecidablePred P] (hp : MeasurableSet {u | P u}) :
    (∫⁻ ω, (if P (ω i) then G ω else 0) ∂seedLaw) =
      unitLaw {u | P u} * ∫⁻ ω, G ω ∂seedLaw := by
  have mp : MeasurableSet {ω : RandomSeeds | P (ω i)} := hp.preimage (measurable_pi_apply i)
  have mq : Measurable (fun ω : RandomSeeds => if P (ω i) then G ω else 0) := Measurable.ite mp hg measurable_const
  rw [refresh i mq,
    ←lintegral_const_mul _ hg]
  apply lintegral_congr_ae
  filter_upwards [h] with ω hω
  have he : (∫⁻ u, {u | P u}.indicator (fun _ => G ω) u ∂unitLaw) =
      unitLaw {u | P u} * G ω := by
    rw [lintegral_indicator hp,setLIntegral_const,mul_comm]
  rw [←he]
  apply lintegral_congr_ae
  filter_upwards [hω] with u hu
  rw [hu];simp [setAt,Set.indicator]

end
end DynCore
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace DynCore
open DynStochMatching.Reward
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section

variable {n : ℕ} {D : Instance n} {ω : RandomSeeds}

abbrev total (D : Instance n) := totalArrivalRate D.toMarkedPoissonData
abbrev arr (D : Instance n) := arrivalTime D.toMarkedPoissonData
abbrev kind (D : Instance n) := arrivalType D.toMarkedPoissonData
abbrev dep (D : Instance n) := departureTime D
abbrev μ (D : Instance n) (i : Fin n) := finiteDeathRate (D.lifetime i)
def beginAt (D : Instance n) (ω : RandomSeeds) (k : ℕ) :=
  ∑ q ∈ Finset.range k, ω (q,0) / total D

def Positive (ω : RandomSeeds) := ∀ i, 0 < ω i

structure Path (D : Instance n) (ω : RandomSeeds) : Prop where
  pos : Positive ω
  birth : ∀ k, 0 < arr D ω k
  strict : StrictMono (arr D ω)
  typ : ∀ k, ∃ i, kind D ω k = some i
  grows : Tendsto (arr D ω) atTop atTop
  dep_arr : ∀ k m, k ≠ m → dep D ω k ≠ arr D ω m
  dep_dep : ∀ k m, k ≠ m → dep D ω k ≠ dep D ω m
lemma total_pos (D : Instance n) (hn : 0 < n) : 0 < total D := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact Finset.sum_pos (fun i _ => D.positive i) Finset.univ_nonempty

lemma arr_eq (D : Instance n) (ω : RandomSeeds) (k : ℕ) :
    arr D ω k = beginAt D ω k + ω (k,0) / total D :=
  Finset.sum_range_succ _ k

lemma arr_pos (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) : 0 < arr D ω k := by
  rw [arr_eq]
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ =>
    (div_pos (hω _) (total_pos D hn)).le) (div_pos (hω _) (total_pos D hn))

lemma arr_strict (D : Instance n) (hn : 0 < n) (hω : Positive ω) : StrictMono (arr D ω) := by
  apply strictMono_nat_of_lt_succ;intro k
  rw [arr_eq D ω (k+1)]
  exact lt_add_of_pos_right _ (div_pos (hω _) (total_pos D hn))

lemma kind_some (D : Instance n) (hn : 0 < n) (hω : Positive ω) (k : ℕ) :
    ∃ i, kind D ω k = some i := by
  by_contra! h
  have hn' : kind D ω k = none := by
    cases e : kind D ω k with
    | some i => exact False.elim (h i e)
    | none => rfl
  let i : Fin n := ⟨n-1,by omega⟩
  unfold kind arrivalType categorical at hn'
  rw [List.find?_eq_none] at hn'
  have hi := hn' i (List.mem_finRange i)
  have he : Finset.univ.filter (fun j => j ≤ i) = Finset.univ := by
    ext j;simp [i,Fin.le_def];omega
  simp only [he, ←Finset.sum_div,decide_eq_true_eq] at hi
  change ¬Real.exp (-ω (k,1)) < total D / total D at hi
  rw [div_self (total_pos D hn).ne',Real.exp_lt_one_iff,neg_neg_iff_pos] at hi
  exact hi (hω _)

lemma dep_eq {i : Fin n} {k : ℕ} (h : kind D ω k = some i) :
    dep D ω k = arr D ω k + ω (k,2) / μ D i := by
  unfold dep departureTime
  rw [show arrivalType _ _ _ = some i from h]
  cases e : D.lifetime i <;> simp [arr,μ,e,finiteDeathRate,lifetimeDuration]

lemma dep_ge (D : Instance n) (hω : Positive ω) (k : ℕ) :
    arr D ω k ≤ dep D ω k := by
  unfold dep departureTime
  split
  · rename_i i _
    cases D.lifetime i with
    | immediate => simp [lifetimeDuration,arr]
    | exponential r hr => exact le_add_of_nonneg_right (div_pos (hω _) hr).le
  · simp [arr]
instance opt_meas {α : Type} : MeasurableSpace (Option α) := ⊤
instance opt_smc {α : Type} : MeasurableSingletonClass (Option α) := ⟨fun _ => trivial⟩

@[fun_prop] lemma arr_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => arr D ω k) := by unfold arr arrivalTime;fun_prop

@[fun_prop] lemma begin_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => beginAt D ω k) := by unfold beginAt;fun_prop

@[fun_prop] lemma cat_meas (n : ℕ) (p : Fin n → ℝ) :
    Measurable (categorical n p) := by
  unfold categorical
  induction List.finRange n with
  | nil => exact measurable_const
  | cons i l ih =>
    simp only [List.find?_cons,Bool.decide_eq_true]
    have hb (z : Prop) [Decidable z] (v : Option (Fin n)) :
        (match decide z with | true => some i | false => v) = if z then some i else v := by
      by_cases hz : z <;> simp [hz]
    convert (Measurable.ite (p:=fun u => u < ∑ j ∈ Finset.univ.filter (fun j => j ≤ i), p j)
      (by measurability) (measurable_const (a:=some i)) ih) using 1
    funext u; split <;> simp_all
    infer_instance

@[fun_prop] lemma kind_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => kind D ω k) := by unfold kind arrivalType;fun_prop
@[fun_prop] lemma dep_meas (D : Instance n) (k : ℕ) :
    Measurable (fun ω => dep D ω k) := by
  let f (p : ℝ × Option (Fin n)) := match p.2 with
    | some i => lifetimeDuration (D.lifetime i) p.1
    | none => (0 : ℝ)
  have mf : Measurable f := by
    apply measurable_from_prod_countable_left
    rintro (_|i)
    · exact measurable_const
    · cases e : D.lifetime i <;>simp [f,e,lifetimeDuration] <;> fun_prop
  exact (arr_meas D k).add (mf.comp ((measurable_pi_apply (k,2)).prodMk (kind_meas D k)))

end
end DynCore
end

open MeasureTheory ProbabilityTheory Filter DynCore DynStochMatching.Reward StationaryBipMatching
open scoped ENNReal Classical

noncomputable section
namespace Vacancy
variable {m k : ℕ}
def V (M : Market m k) (H : Finset (Fin m)) (r : ℝ) : ℝ :=
  Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i * (1 - Real.exp (-M.patience i * r))))
def hazardRate (M : Market m k) (H : Finset (Fin m)) (r : ℝ) : ℝ :=
  ∑ i ∈ H, M.offRate i * Real.exp (-M.patience i * r)

lemma deriv_V (M : Market m k) (H : Finset (Fin m)) (r : ℝ) :
    HasDerivAt (V M H) (-hazardRate M H r * V M H r) r := by
  have h (i : Fin m) :
      HasDerivAt (fun x => M.offRate i / M.patience i * (1 - Real.exp (-M.patience i * x)))
        (M.offRate i * Real.exp (-M.patience i * r)) r := by
    convert (((((hasDerivAt_id r).const_mul (-M.patience i)).exp).const_sub 1).const_mul
      (M.offRate i / M.patience i)) using 1
    all_goals first | rfl | (dsimp [id, Function.comp_def] <;> field_simp [(M.patience_pos i).ne'] <;> ring)
  convert ((HasDerivAt.fun_sum fun i (_ : i ∈ H) => h i).neg.exp) using 1 <;>
    first | rfl | (dsimp [V,hazardRate];ring)
lemma V_zero (M : Market m k) (H : Finset (Fin m)) : V M H 0 = 1 := by simp [V]
lemma V_le (M : Market m k) (H : Finset (Fin m)) {r : ℝ} (hr : 0 ≤ r) : V M H r ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  apply neg_nonpos.mpr
  refine Finset.sum_nonneg fun i _ => mul_nonneg (div_nonneg (M.offRate_pos i).le
    (M.patience_pos i).le) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (M.patience_pos i).le) hr
lemma V_lower (M : Market m k) (H : Finset (Fin m)) (r : ℝ) :
    Real.exp (-(∑ i ∈ H,M.offRate i/M.patience i)) ≤ V M H r := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right
    (div_nonneg (M.offRate_pos i).le (M.patience_pos i).le) (by linarith [Real.exp_pos (-M.patience i*r)])
lemma renewal (M : Market m k) (H : Finset (Fin m)) {L r : ℝ} (hL : 0 < L) :
    Real.exp (-(L*r)) + (∫ x in 0..L*r, Real.exp (-x) *
        (1 - hazardRate M H (r-x/L)/L) * V M H (r-x/L)) = V M H r := by
  let f := fun x : ℝ => -(Real.exp (-x)*V M H (r-x/L))
  have deriv (x : ℝ) : HasDerivAt f (Real.exp (-x) *
      (1 - hazardRate M H (r-x/L)/L) * V M H (r-x/L)) x := by
    convert ((((hasDerivAt_id x).neg.exp).mul ((deriv_V M H (r-x/L)).comp x
      (((hasDerivAt_id x).div_const L).const_sub r))).neg) using 1
    all_goals first | rfl | (dsimp [id,f,Function.comp_def];ring)
  have contV : Continuous (V M H) := continuous_iff_continuousAt.mpr
    fun x => (deriv_V M H x).continuousAt
  have contH : Continuous (hazardRate M H) := by unfold hazardRate;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [f,hL.ne',V_zero]
abbrev markLaw := unitLaw.prod unitLaw
def markType (M : Market m k) (y : ℝ) :=
  categorical (m+k) (fun i => M.toInstance.arrivalRate i / total M.toInstance) (Real.exp (-y))
def hit (M : Market m k) (H : Finset (Fin m)) (r : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ i ∈ H, markType M p.1 = some (Fin.castAdd k i) ∧ M.patience i * r ≤ p.2}
@[fun_prop] lemma mark_meas (M : Market m k) : Measurable (markType M) := by
  unfold markType;fun_prop
lemma hit_eq (M : Market m k) (H : Finset (Fin m)) (r : ℝ) :
    hit M H r = ⋃ i ∈ H, {y | markType M y = some (Fin.castAdd k i)} ×ˢ Set.Ici (M.patience i*r) := by
  ext p;simp [hit];grind
lemma hit_meas (M : Market m k) (H : Finset (Fin m)) (r : ℝ) : MeasurableSet (hit M H r) := by
  rw [hit_eq];measurability
lemma prob_hit (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    markLaw.real (hit M H r) = hazardRate M H r / total M.toInstance := by
  have hL := total_pos M.toInstance hn
  rw [hit_eq,measureReal_biUnion_finset,hazardRate,Finset.sum_div]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [measureReal_prod_prod]
    have ht : unitLaw.real {y | markType M y = some (Fin.castAdd k i)} =
        M.offRate i / total M.toInstance := by
      convert cat_prob (p:=fun a => M.toInstance.arrivalRate a / total M.toInstance)
        (fun a => (div_pos (M.toInstance.positive a) hL).le) (by rw [← Finset.sum_div];exact div_self hL.ne')
        (Fin.castAdd k i) using 1
      all_goals first | rfl | simp [Market.toInstance,Market.allRates]
    have ht' : unitLaw.real (Set.Ici (M.patience i*r)) = Real.exp (-(M.patience i*r)) := by
      refine (measureReal_congr ?_).trans (tail (mul_nonneg (M.patience_pos i).le hr))
      filter_upwards [ae_ne_const (M.patience i*r)] with z hz
      apply propext; change _ ≤ z ↔ _ < z; constructor <;> intro h <;> order
    rw [ht,ht',neg_mul];ring
  · intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro p hp hp'
    have he : some (Fin.castAdd k i) = some (Fin.castAdd k j) := hp.1.symm.trans hp'.1
    exact hij (Fin.ext (congrArg (Fin.val (n:=m+k)) (Option.some.inj he)))
  · intro i _;measurability
lemma renewal_exp (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    let L := total M.toInstance
    (∫⁻ x, (if x < L*r then ENNReal.ofReal ((1 - hazardRate M H (r-x/L)/L)*V M H (r-x/L))
      else 1) ∂unitLaw) = ENNReal.ofReal (V M H r) := by
  let L := total M.toInstance
  have hL : 0 < L := total_pos M.toInstance hn
  let q := fun x : ℝ => (1 - hazardRate M H (r-x/L)/L)*V M H (r-x/L)
  let I := Set.Ioc 0 (L*r)
  have mI : MeasurableSet I := measurableSet_Ioc
  have cq : Continuous q := by unfold q hazardRate V;fun_prop
  have hq {x : ℝ} (hx : x ∈ I) : 0 ≤ q x := by
    have hr' : 0 ≤ r-x/L := by have := (div_le_iff₀ hL).mpr (mul_comm L r ▸ hx.2);linarith
    have hh := prob_hit M hn H hr'
    have h1 := measureReal_le_one (μ:=markLaw) (s:=hit M H (r-x/L))
    exact mul_nonneg (sub_nonneg.mpr (hh ▸ h1)) (Real.exp_pos _).le
  have he : (∫⁻ x in I, ENNReal.ofReal (q x) ∂unitLaw) =
      ENNReal.ofReal (∫ x in 0..L*r, Real.exp (-x)*q x) := by
    rw [intervalIntegral.integral_of_le (mul_nonneg hL.le hr)]
    change (∫⁻ x in I, _ ∂volume.withDensity (exponentialPDF 1)) = _
    rw [restrict_withDensity mI,lintegral_withDensity_eq_lintegral_mul _ density_meas
      cq.measurable.ennreal_ofReal,ofReal_integral_eq_lintegral_ofReal]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem mI] with x hx
      simp [exponentialPDF_of_nonneg hx.1.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
    · exact (show Continuous (fun x : ℝ => Real.exp (-x)*q x) by fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem mI] with x hx
      exact mul_nonneg (Real.exp_pos _).le (hq hx)
  have main : (∫⁻ x, (if x < L*r then ENNReal.ofReal (q x) else 1) ∂unitLaw) =
      unitLaw (Set.Ioi (L*r)) + ∫⁻ x in I, ENNReal.ofReal (q x) ∂unitLaw := by
    rw [← lintegral_indicator_one measurableSet_Ioi,← lintegral_indicator mI,
      ←lintegral_add_left (f:=((Set.Ioi (L*r)).indicator (1 : ℝ → ℝ≥0∞))) (by measurability)]
    apply lintegral_congr_ae
    filter_upwards [pos_seed, ae_ne_const (L*r)] with x hx hne
    rcases lt_or_gt_of_ne hne with h|h <;> simp [I,Set.indicator,Set.mem_Ioc,Set.mem_Ioi,h,h.le,h.not_gt,h.not_ge,hx]
  change (∫⁻ x, (if x < L*r then ENNReal.ofReal (q x) else 1) ∂unitLaw) = _
  rw [main,he,show unitLaw (Set.Ioi (L*r)) = ENNReal.ofReal (Real.exp (-(L*r))) by
    rw [←tail (mul_nonneg hL.le hr), measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
  have hi : 0 ≤ ∫ x in 0..L*r, Real.exp (-x)*q x := by
    rw [intervalIntegral.integral_of_le (mul_nonneg hL.le hr)]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem mI] with x hx
    exact mul_nonneg (Real.exp_pos _).le (hq hx)
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le hi]
  apply congrArg ENNReal.ofReal
  simpa only [q,mul_assoc] using (renewal M H (r:=r) hL)
def newRow (n : ℕ) (ω : RandomSeeds) (x : ℝ) (p : ℝ × ℝ) : RandomSeeds :=
  setAt (n,2) (setAt (n,1) (setAt (n,0) ω x) p.1) p.2
lemma rowLaw (n : ℕ) :
    MeasurePreserving (fun u : (RandomSeeds × ℝ) × (ℝ × ℝ) => newRow n u.1.1 u.1.2 u.2)
      ((seedLaw.prod unitLaw).prod markLaw) seedLaw := by
  have p := (pres_setAt (n,2)).comp (((pres_setAt (n,1)).comp
    ((pres_setAt (n,0)).prod (MeasurePreserving.id unitLaw))).prod (MeasurePreserving.id unitLaw))
  exact p.comp (measurePreserving_prodAssoc (seedLaw.prod unitLaw) unitLaw unitLaw).symm
lemma refreshRow (n : ℕ) {G : RandomSeeds → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, G ω ∂seedLaw) = ∫⁻ ω, ∫⁻ x, ∫⁻ p, G (newRow n ω x p) ∂markLaw ∂unitLaw ∂seedLaw := by
  have hm : Measurable (fun u : (RandomSeeds × ℝ) × ℝ × ℝ => G (newRow n u.1.1 u.1.2 u.2)) := hG.comp (rowLaw n).measurable
  rw [← (rowLaw n).lintegral_comp hG, lintegral_prod _ hm.aemeasurable,
    lintegral_prod _ hm.lintegral_prod_right.aemeasurable]
lemma row_here (n : ℕ) (ω : RandomSeeds) (x : ℝ) (p : ℝ × ℝ) :
    newRow n ω x p (n,0) = x ∧ newRow n ω x p (n,1) = p.1 ∧ newRow n ω x p (n,2) = p.2 := by
  simp [newRow,setAt,Function.update]
lemma row_past (n : ℕ) (ω : RandomSeeds) (x : ℝ) (p : ℝ × ℝ) {a : ℕ} (h : a < n) (b : ℕ) :
    newRow n ω x p (a,b) = ω (a,b) := by
  simp [newRow,setAt,Function.update,h.ne]

def vacant (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) (ω : RandomSeeds) : Prop :=
  ∀ a < n, arr M.toInstance ω a < T →
    (ω (a,1), ω (a,2)) ∉ hit M H (T-arr M.toInstance ω a)
lemma vac_meas (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) :
    MeasurableSet {ω | vacant M H T n ω} := by unfold vacant hit;measurability
lemma past_begin (D : Instance (m+k)) (n : ℕ) (ω : RandomSeeds) (x : ℝ) (p : ℝ × ℝ) :
    beginAt D (newRow n ω x p) n = beginAt D ω n := by
  apply Finset.sum_congr rfl
  intro a ha;rw [row_past n ω x p (Finset.mem_range.mp ha)]
lemma past_vac (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) (ω : RandomSeeds)
    (x : ℝ) (p : ℝ × ℝ) : vacant M H T n (newRow n ω x p) ↔ vacant M H T n ω := by
  unfold vacant
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  have ha' : arr M.toInstance (newRow n ω x p) a = arr M.toInstance ω a := by
    apply Finset.sum_congr rfl
    intro b hb
    rw [row_past n ω x p (by have := Finset.mem_range.mp hb;omega : b < n)]
  rw [ha',row_past n ω x p ha,row_past n ω x p ha]
def value (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) (ω : RandomSeeds) : ℝ≥0∞ :=
  if vacant M H T n ω then ENNReal.ofReal (V M H (max 0 (T - beginAt M.toInstance ω n))) else 0
lemma value_meas (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) :
    Measurable (value M H T n) := by
  exact Measurable.ite (vac_meas M H T n) (by unfold V;fun_prop) measurable_const
lemma mark_avg (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ p, (if p ∉ hit M H r then ENNReal.ofReal (V M H r) else 0) ∂markLaw) =
      ENNReal.ofReal ((1 - hazardRate M H r / total M.toInstance)*V M H r) := by
  let A := hit M H r
  have hA : MeasurableSet A := hit_meas M H r
  have hrewrite (p : ℝ × ℝ) : (if p ∉ hit M H r then ENNReal.ofReal (V M H r) else 0) =
      Aᶜ.indicator (fun _ => ENNReal.ofReal (V M H r)) p := by
    by_cases hp : p ∈ hit M H r <;> simp [Set.indicator,A,hp]
  simp_rw [hrewrite]
  rw [lintegral_indicator hA.compl,setLIntegral_const,mul_comm]
  have he : markLaw Aᶜ = ENNReal.ofReal (1 - hazardRate M H r / total M.toInstance) := by
    rw [←prob_hit M hn H hr, ← probReal_univ (μ:=markLaw),← measureReal_compl hA,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [he,ENNReal.ofReal_mul (by rw [←prob_hit M hn H hr];exact sub_nonneg.mpr measureReal_le_one)]
lemma vac_succ (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) (ω : RandomSeeds) :
    vacant M H T (n+1) ω ↔ vacant M H T n ω ∧ (arr M.toInstance ω n < T →
      (ω (n,1),ω (n,2)) ∉ hit M H (T-arr M.toInstance ω n)) := by
  constructor
  · intro h;exact ⟨fun a ha => h a (by omega),h n (by omega)⟩
  · rintro ⟨h,h'⟩ a ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt|rfl
    · exact h a hlt
    · exact h'
lemma step (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) (T : ℝ) (n : ℕ) (ω : RandomSeeds) :
    (∫⁻ x, ∫⁻ p, value M H T (n+1) (newRow n ω x p) ∂markLaw ∂unitLaw) =
      value M H T n ω := by
  let L := total M.toInstance
  let r := T - beginAt M.toInstance ω n
  have hL : 0 < L := total_pos M.toInstance hn
  have eq (x : ℝ) (p : ℝ × ℝ) :
      arr M.toInstance (newRow n ω x p) n = beginAt M.toInstance ω n + x/L := by
    rw [arr_eq,past_begin,(row_here ..).1]
  have he (x : ℝ) (p : ℝ × ℝ) :
      value M H T (n+1) (newRow n ω x p) =
        if vacant M H T n ω then
          (if x < L*r then (if p ∉ hit M H (r-x/L) then ENNReal.ofReal (V M H (r-x/L)) else 0)
          else 1) else 0 := by
    have eb : beginAt M.toInstance (newRow n ω x p) (n+1) =
        beginAt M.toInstance ω n + x/L := eq x p
    have e := eq x p
    have e' : T - (beginAt M.toInstance ω n + x/L) = r - x/L := by dsimp [r];ring
    simp only [value,vac_succ,past_vac,e,eb,(row_here n ω x p).2.1,(row_here n ω x p).2.2,
      Prod.mk.eta,e']
    by_cases h : x < L*r
    · have hx : x/L < r := (div_lt_iff₀ hL).mpr ((mul_comm r L) ▸ h)
      have ha : beginAt M.toInstance ω n + x/L < T := by dsimp [r] at hx;linarith
      simp [h,ha,max_eq_right (sub_nonneg.mpr hx.le),ite_and]
    · have hx : r ≤ x/L := (le_div_iff₀ hL).mpr (by simpa only [mul_comm r L] using le_of_not_gt h)
      have ha : ¬beginAt M.toInstance ω n + x/L < T := by dsimp [r] at hx;linarith
      simp [h,ha,max_eq_left (sub_nonpos.mpr hx),V_zero]
  simp_rw [he]
  by_cases hv : vacant M H T n ω
  · simp only [if_pos hv,value]
    change _ = ENNReal.ofReal (V M H (max 0 r))
    by_cases hr : 0 ≤ r
    · rw [max_eq_right hr,← renewal_exp M hn H hr]
      apply lintegral_congr;intro x
      change _ = if x < L*r then _ else _
      by_cases h : x < L*r
      · have h' := (div_lt_iff₀ hL).mpr ((mul_comm r L) ▸ h)
        simpa only [h,if_true] using mark_avg M hn H (sub_nonneg.mpr h'.le)
      · simp [h,L] at *
    · rw [max_eq_left (le_of_not_ge hr),V_zero];simp only [ENNReal.ofReal_one]
      calc
        _ = ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂unitLaw := ?_
        _ = 1 := by simp
      apply lintegral_congr_ae
      filter_upwards [pos_seed] with x hx
      simp [show ¬x < L*r by nlinarith [mul_nonpos_of_nonneg_of_nonpos hL.le (le_of_not_ge hr)]]
  · simp [hv,value]
lemma value_avg (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (∫⁻ ω, value M H T n ω ∂seedLaw) = ENNReal.ofReal (V M H T) := by
  induction n with
  | zero => simp [value,vacant,beginAt,max_eq_right hT]
  | succ n ih =>
    rw [refreshRow n (value_meas M H T (n+1))]
    simpa only [step M hn H T n] using ih
lemma vacancy_bound (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {T : ℝ} (hT : 0 ≤ T) :
    ENNReal.ofReal (V M H T) ≤ seedLaw (⋂ n : ℕ, {ω | vacant M H T n ω}) := by
  have ha : Antitone (fun n : ℕ => {ω | vacant M H T n ω}) :=
    fun _ _ hab _ hw a ha => hw a (ha.trans_le hab)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_measure_iInter_atTop (μ:=seedLaw) (fun n => (vac_meas M H T n).nullMeasurableSet)
      ha ⟨0,measure_ne_top _ _⟩)
  intro n
  rw [← value_avg M hn H hT n]
  change _ ≤ seedLaw {ω | vacant M H T n ω}
  rw [←lintegral_indicator_one (vac_meas M H T n)]
  apply lintegral_mono
  intro ω
  by_cases h : vacant M H T n ω
  · simpa [h,Set.indicator,value] using
      (ENNReal.ofReal_le_one.mpr (V_le M H (le_max_left 0 (T-beginAt M.toInstance ω n))))
  · simp [value,h]
def pool (M : Market m k) (H : Finset (Fin m)) (t : ℝ) (ω : RandomSeeds) : Prop :=
  ∃ (a : ℕ) (i : Fin m), i ∈ H ∧ kind M.toInstance ω a = some (Fin.castAdd k i) ∧
    arr M.toInstance ω a < t ∧ t ≤ dep M.toInstance ω a
lemma pool_meas (M : Market m k) (H : Finset (Fin m)) :
    MeasurableSet {p : ℝ × RandomSeeds | pool M H p.1 p.2} := by unfold pool;measurability
lemma pool_vac (M : Market m k) (H : Finset (Fin m)) (t : ℝ) (ω : RandomSeeds) :
    ¬pool M H t ω ↔ ∀ n, vacant M H t n ω := by
  have he {a : ℕ} {i : Fin m} (hi : kind M.toInstance ω a = some (Fin.castAdd k i)) :
      t ≤ dep M.toInstance ω a ↔ M.patience i * (t-arr M.toInstance ω a) ≤ ω (a,2) := by
    rw [dep_eq hi]
    have hμ : DynCore.μ M.toInstance (Fin.castAdd k i) = M.patience i := by
      simp [DynCore.μ,Market.toInstance,Market.lifetimes,finiteDeathRate]
    rw [hμ,← sub_le_iff_le_add',le_div_iff₀ (M.patience_pos i),mul_comm]
  constructor
  · intro hn n a ha hat hp
    obtain ⟨i,hi,hk,hl⟩ := hp
    exact hn ⟨a,i,hi,hk,hat,(he hk).mpr hl⟩
  · rintro h ⟨a,i,hi,hk,hat,hl⟩
    exact h (a+1) a (by omega) hat ⟨i,hi,hk,(he hk).mp hl⟩
lemma pool_bound (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {T : ℝ} (hT : 0 ≤ T) :
    seedLaw {ω | pool M H T ω} ≤ ENNReal.ofReal (1 - Real.exp (-(∑ i ∈ H,M.offRate i/M.patience i))) := by
  let A := {ω | pool M H T ω}
  have hm : MeasurableSet A := (pool_meas M H).preimage (measurable_const.prodMk measurable_id)
  have he : Aᶜ = ⋂ n, {ω | vacant M H T n ω} := by ext ω;simpa [A] using pool_vac M H T ω
  have lower := (ENNReal.ofReal_le_ofReal (V_lower M H T)).trans (vacancy_bound M hn H hT)
  rw [←he] at lower
  have h := ENNReal.toReal_mono (measure_ne_top _ _) lower
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,←measureReal_def,measureReal_compl hm,probReal_univ] at h
  rw [← ENNReal.ofReal_toReal (measure_ne_top seedLaw A)]
  apply ENNReal.ofReal_le_ofReal
  change seedLaw.real A ≤ _
  linarith
end Vacancy
theorem solution {m k : ℕ} (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    seedLaw {ω | ∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < t ∧ t ≤ departureTime M.toInstance ω a} ≤
      ENNReal.ofReal (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i))) := by
  exact Vacancy.pool_bound M hn H ht
