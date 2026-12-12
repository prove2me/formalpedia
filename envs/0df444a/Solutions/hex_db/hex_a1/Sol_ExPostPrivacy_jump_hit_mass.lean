-- Prove2me | solution 1 for ExPostPrivacy.jump_hit_mass
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:22:10.760774+00:00
-- url     : https://prove2.me/submissions/b0fed74d-8fa0-4c22-bf4a-e664fbb7d1d5

import Definitions.hex_43.hex_01.Def_ExPostPrivacy_Reduced
import Theorems.hex_15.hex_8a.Thm_ExPostPrivacy_whitehouse_theorem_D_1
import Theorems.hex_66.hex_c0.Thm_ExPostPrivacy_laplace_prefix
open MeasureTheory ProbabilityTheory Finset ExPostPrivacy
open scoped ENNReal NNReal
noncomputable section
private def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

private theorem ex_add (s t : ℝ) : ex (s+t) = ex s * ex t := by
  unfold ex
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem ex_pow (s t : ℝ) : ex s ^ t = ex (s*t) := by
  unfold ex
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), Real.exp_mul]

private theorem ex_fin (s : ℝ) : ex s ≠ ⊤ := ENNReal.ofReal_ne_top
private theorem ex_pos (s : ℝ) : 0 < ex s := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
private theorem ex_zero : ex 0 = 1 := by simp [ex]


private theorem noise_up (s D : ℝ) (hs : 0 < s) (hd : 0 ≤ D) (U V : Set ℝ)
    (hu : MeasurableSet U) (hv : MeasurableSet V) (h : ∀ x ∈ U, D+x ∈ V) :
    ex (-(D/s)) * PrivLearn.Generic.laplace s U ≤ PrivLearn.Generic.laplace s V := by
  let d := fun x : ℝ => ENNReal.ofReal (Real.exp (-|x|/s)/(2*s))
  unfold PrivLearn.Generic.laplace
  rw [withDensity_apply _ hu, withDensity_apply _ hv, ← lintegral_indicator hu, ← lintegral_indicator hv,
    ← lintegral_const_mul' _ _ (ex_fin _), ← lintegral_add_left_eq_self (V.indicator d) D]
  apply lintegral_mono
  intro x
  change ex (-(D/s)) * U.indicator d x ≤ V.indicator d (D+x)
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h x hx)]
    unfold d ex
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_div_assoc, ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [← neg_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [abs_add_le D x, abs_of_nonneg hd]) hs.le
  · rw [Set.indicator_of_notMem hx,mul_zero]
    exact zero_le

private def tests (n : ℕ) (b : Bool) (j : ℕ) (v : ℝ) : Prop :=
  (j < n → v < 0) ∧ (j = n → (0 ≤ v ↔ b = true))

private theorem test_meas {Z : Type} [MeasurableSpace Z] (n : ℕ) (b : Bool) (j : ℕ)
    {v : Z → ℝ} (hv : Measurable v) : MeasurableSet {z | tests n b j (v z)} := by
  have hu := measurableSet_lt hv (measurable_const (a := (0:ℝ)))
  have hw := measurableSet_le (measurable_const (a := (0:ℝ))) hv
  rcases lt_trichotomy j n with hj|hj|hj
  · simpa [tests,hj,hj.ne] using hu
  · subst j
    cases b
    · simpa [tests] using hu
    · simpa [tests] using hw
  · simp [tests,hj.not_gt,hj.ne']

private theorem mark_compare {k : ℕ} (n : ℕ) (hn : n ≤ k) (b : Bool) (D : ℝ) (hd : 0 < D)
    (v v' s m : Fin (k+1) → ℝ) (hs : ∀ i, 0 < s i) (hm : ∀ i, 0 < m i)
    (hg : Schedule) (hmul : ∀ i, m i * s i = 2 * hg.t i.val)
    (hsens : ∀ i, |v i - v' i| ≤ D) (w : Trace 1) :
    let P := Measure.pi fun i => PrivLearn.Generic.laplace (s i)
    ex (-(D/hg.t n)) * P {z | ∀ j, tests n b j.val (v j + m j * z j - w j.val 0)} ≤
      P {z | ∀ j, tests n b j.val (v' j + m j * z j - (D + w j.val 0))} := by
  let i : Fin (k+1) := ⟨n,Nat.lt_succ_of_le hn⟩
  let A (j : Fin (k+1)) := {z : ℝ | tests n b j.val (v j + m j*z - w j.val 0)}
  let B (j : Fin (k+1)) := {z : ℝ | tests n b j.val (v' j + m j*z - (D+w j.val 0))}
  let L := fun j => PrivLearn.Generic.laplace (s j)
  have hsL : ∀ j, SigmaFinite (L j) := by intro j; unfold L PrivLearn.Generic.laplace; infer_instance
  have hh (j : Fin (k+1)) :
      (if j = i then ex (-(D/hg.t n)) else 1) * L j (A j) ≤ L j (B j) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hsens j)
    split
    · next he =>
      subst j
      cases b
      · have he : ex (-(D/hg.t n)) ≤ 1 := by
          rw [← ex_zero]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg hd.le (hg.pos _).le)))
        refine (mul_le_mul_left he _).trans ?_
        rw [one_mul]
        apply measure_mono
        intro z hz
        have ht := (show tests n false n (v i + m i*z - w n 0) from hz).2 rfl
        change tests n false n _
        exact ⟨by simp, fun _ => by simp at ht ⊢; linarith⟩
      · have hv : 0 < m i := hm i
        have hw : 0 < s i := hs i
        have eq : 2*D / m i / s i = D / hg.t n := by
          rw [div_div,hmul]
          change _ = D / hg.t i.val
          exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)
        rw [← eq]
        apply noise_up (s i) (2*D/m i) hw (by positivity) _ _
          (test_meas _ _ _ (by fun_prop)) (test_meas _ _ _ (by fun_prop))
        intro z hz
        have ht := (show tests n true n (v i + m i*z - w n 0) from hz).2 rfl
        change tests n true n (v' i + m i * (2 * D / m i + z) - (D + w n 0))
        rw [mul_add, mul_div_cancel₀ _ hv.ne']
        exact ⟨by simp, fun _ => by simp at ht ⊢; linarith⟩
    · next he =>
      rw [one_mul]
      apply measure_mono
      intro z hz
      have hne : j.val ≠ n := fun h => he (Fin.ext h)
      exact ⟨fun h => by linarith [(show tests n b j.val (v j + m j*z - w j.val 0) from hz).1 h],
        fun h => False.elim (hne h)⟩
  have H := Finset.prod_le_prod' (s := Finset.univ) fun j _ => hh j
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ i (fun _ => ex (-(D/hg.t n))),
    if_pos (Finset.mem_univ i), ← Measure.pi_pi L A, ← Measure.pi_pi L B] at H
  simpa [Set.pi,A,B,L] using H

private theorem threshold_integral (g : Schedule) (ν : Measure (Trace 1)) (hn : LaplacePath g ν)
    (n : ℕ) (D : ℝ) (hd : 0 < D) (f f' : Trace 1 → ℝ≥0∞)
    (mf' : Measurable f')
    (hf : ∀ z, f' z = f' (clip n z))
    (h : ∀ w, ex (-(D/g.t n)) * f w ≤ f' (fun j => (fun _ => D) + w j)) :
    ex (-(2*D/g.t n)) * (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, f' w ∂ν := by
  let a := fun x : ℝ => (fun _ : Fin 1 => x)
  let shift := fun x : ℝ => (fun w : Trace 1 => fun i => a x + w i)
  let Q := fun x => (ν.map (shift x)).map (clip n)
  have ms (x : ℝ) : Measurable (shift x) :=
    measurable_pi_lambda _ fun j => measurable_const.add (measurable_pi_apply j)
  have mc : Measurable (clip (Y := Vec 1) n) := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hmap (x : ℝ) : (∫⁻ w, f' w ∂Q x) = ∫⁻ w, f' (shift x w) ∂ν := by
    unfold Q
    rw [lintegral_map mf' mc,lintegral_map (f := fun w => f' (clip n w)) (mf'.comp mc) (ms x)]
    exact lintegral_congr fun w => (hf _).symm
  have hdif : ∀ x x' : ℝ, x = D ∧ x' = 0 → ∑ i, |a x i - a x' i| ≤ D := by
    rintro _ _ ⟨rfl,rfl⟩
    simp [a,abs_of_pos hd]
  have hdp : Q D ≤ ex (D/g.t n) • Q 0 := by
    apply Measure.le_iff.mpr
    intro S hS
    have hh := (laplace_prefix (fun x x' => x = D ∧ x' = 0) a D hd hdif g ν hn).2 n
      D 0 ⟨rfl,rfl⟩ S hS
    rw [Measure.smul_apply, smul_eq_mul]
    simp only [ENNReal.ofReal_zero, add_zero] at hh
    exact hh
  have bound := lintegral_mono' hdp (le_refl f')
  rw [lintegral_smul_measure,smul_eq_mul,hmap,hmap] at bound
  have h0 : shift 0 = id := by funext w i j; simp [shift,a]
  rw [h0] at bound
  rw [show -(2*D/g.t n) = -(D/g.t n)+ -(D/g.t n) by ring, ex_add,mul_assoc]
  have hi : ex (-(D/g.t n)) * (∫⁻ w, f w ∂ν) ≤ ∫⁻ w, f' (shift D w) ∂ν := by
    rw [← lintegral_const_mul' _ _ (ex_fin _)]
    exact lintegral_mono h
  refine (mul_le_mul_right (hi.trans bound) _).trans_eq ?_
  rw [← mul_assoc, ← ex_add,neg_add_cancel,ex_zero,one_mul]
  rfl

private def slices {k : ℕ} (v m : Fin (k+1) → ℝ) (n : ℕ) (b : Bool) :
    Set (Trace 1 × (Fin (k+1) → ℝ)) :=
  {z | ∀ j, tests n b j.val (v j + m j*z.2 j - z.1 j.val 0)}

private theorem mslice {k : ℕ} (v m : Fin (k+1) → ℝ) (n : ℕ) (b : Bool) :
    MeasurableSet (slices v m n b) := by
  simp only [slices, Set.ofPred_forall]
  exact MeasurableSet.iInter (fun j => test_meas _ _ _ (by fun_prop))

private theorem slice_bound {k : ℕ} (n : ℕ) (hn : n ≤ k) (b : Bool) (D : ℝ) (hd : 0 < D)
    (v v' s m : Fin (k+1) → ℝ) (hs : ∀ i, 0 < s i) (hm : ∀ i, 0 < m i)
    (g : Schedule) (hmul : ∀ i, m i * s i = 2 * g.t i.val)
    (hsens : ∀ i, |v i - v' i| ≤ D) (ν : Measure (Trace 1)) (hl : LaplacePath g ν) :
    let P := ν.prod (Measure.pi fun i => PrivLearn.Generic.laplace (s i))
    ex (-(2*D/g.t n)) * P (slices v m n b) ≤ P (slices v' m n b) := by
  have hi (j : Fin (k+1)) : SigmaFinite (PrivLearn.Generic.laplace (s j)) := by
    unfold PrivLearn.Generic.laplace
    infer_instance
  dsimp only
  rw [Measure.prod_apply (mslice ..),Measure.prod_apply (mslice ..)]
  apply threshold_integral g ν hl n D hd _ _ (measurable_measure_prodMk_left (mslice ..))
  · intro z
    apply congrArg (Measure.pi _)
    ext w
    simp only [slices,Set.mem_preimage,Set.mem_ofPred_eq]
    apply forall_congr'
    intro j
    by_cases h : j.val ≤ n
    · simp [clip,min_eq_left h]
    · simp [tests,not_lt_of_ge (le_of_not_ge h),ne_of_gt (lt_of_not_ge h)]
  · exact mark_compare n hn b D hd v v' s m hs hm g hmul hsens
private def markAt (k : ℕ) (z : Marks) : ℝ × ℝ :=
  if h : k < z.1 then z.2 ⟨k,h⟩ else 0

private theorem marks_meas {Y : Type} [MeasurableSpace Y] {f : Marks → Y}
    (h : ∀ n, Measurable (fun x : Fin n → ℝ × ℝ => f ⟨n,x⟩)) : Measurable f := by
  intro A hA
  apply MeasurableSpace.measurableSet_iInf.mpr
  exact fun n => h n hA

private theorem jumps_meas (η U : ℝ) :
    Measurable (fun p : ℝ≥0 × JumpSeed => jumps η U p.1 p.2) := by
  have hm (k : ℕ) : Measurable (markAt k) := by
    apply marks_meas
    intro n
    by_cases h : k < n
    · simpa [markAt,h] using measurable_pi_apply (⟨k,h⟩ : Fin n) (X := fun _ => ℝ × ℝ)
    · simp [markAt,h,measurable_const]
  have hn : Measurable (fun z : Marks => z.1) := marks_meas (fun _ => measurable_const)
  let f (n : ℕ) (p : ℝ≥0 × JumpSeed) := p.2.1 + ∑ i : Fin n,
    let r := jumpTime η U (markAt i.val p.2.2).1
    if r ≤ p.1 then r * (markAt i.val p.2.2).2 else 0
  have hf (n : ℕ) : Measurable (f n) := by
    apply Measurable.add measurable_snd.fst
    apply Finset.measurable_fun_sum
    intro i _
    have hz : Measurable (fun p : ℝ≥0 × JumpSeed => markAt i.val p.2.2) := (hm i.val).comp measurable_snd.snd
    have hr : Measurable (fun p : ℝ≥0 × JumpSeed => jumpTime η U (markAt i.val p.2.2).1) :=
      measurable_const.mul (hz.fst.mul measurable_const).exp
    exact Measurable.ite (measurableSet_le hr measurable_fst.coe_nnreal_real)
      (hr.mul hz.snd) measurable_const
  have h : Measurable (fun p : ℕ × (ℝ≥0 × JumpSeed) => f p.1 p.2) :=
    measurable_from_prod_countable_right hf
  have hh : Measurable (fun p : ℝ≥0 × JumpSeed => f p.2.2.1 p) :=
    h.comp ((hn.comp measurable_snd.snd).prodMk measurable_id)
  convert hh using 1
  funext p
  unfold jumps f
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [markAt,dif_pos i.isLt]

theorem solution {X Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (adj : X → X → Prop) (G : Trials X Y) (hs : G.sensitive adj)
    (ν : Measure (ℕ → ℝ)) (hn : Fresh ν) :
    let P := (jumpLaw G.η G.U).prod ν
    ∀ x x', adj x x' → ∀ n w,
      ENNReal.ofReal (Real.exp (-G.price n w)) * P {z | (w,z) ∈ G.first x n} ≤
        P {z | (w,z) ∈ G.first x' n} := by
  dsimp only
  intro x x' hx n w
  let g : Schedule := ⟨fun i => G.scale i w,
    fun i => G.floor_pos.trans_le (G.bounds i w).1,fun _ _ h => G.dec w h⟩
  have hU := (G.bounds 0 w).1.trans (G.bounds 0 w).2
  obtain ⟨hprob,_,hl⟩ := whitehouse_theorem_D_1 G.η G.U G.floor_pos hU
  let J := jumpLaw G.η G.U
  let path := fun (z : JumpSeed) (i : ℕ) (_ : Fin 1) => jumps G.η G.U (G.scale i w) z
  have mp : Measurable path := measurable_pi_lambda _ fun _ =>
    measurable_pi_lambda _ fun _ => (jumps_meas _ _).comp (measurable_const.prodMk measurable_id)
  have hpath : LaplacePath g (J.map path) := by
    let E := fun z : Fin 1 → JumpSeed => z 0
    have he : (jumpProduct 1 G.η G.U).map E = J := (measurePreserving_eval (fun _ : Fin 1 => J) 0).map_eq
    have hh := hl 1 g (fun i => G.bounds i w)
    have eq : path ∘ E = (fun (z : Fin 1 → JumpSeed) (i : ℕ) =>
        jumpVector G.η G.U (g.t i).toNNReal z) := by
      funext z i j
      have hj : j = 0 := Subsingleton.elim _ _
      simp [path,E,jumpVector,g,hj]
    have hm : J.map path = (jumpProduct 1 G.η G.U).map (path ∘ E) := by
      rw [← Measure.map_map mp (measurable_pi_apply 0), he]
    rw [hm,eq]
    exact hh
  let fresh := fun (z : ℕ → ℝ) (i : Fin (n+1)) => z i.val
  let L := Measure.pi fun _ : Fin (n+1) => PrivLearn.Generic.laplace 1
  have mf : Measurable fresh := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hf : ν.map fresh = L := by
    have h := hn.2.1.precomp (g := fun j : Fin (n+1) => j.val) Fin.val_injective
    have hmap := h.map_fun_eq_pi_map (fun i => (measurable_pi_apply i.val).aemeasurable)
    convert hmap using 1
    unfold L
    exact congrArg Measure.pi (funext fun j => (hn.2.2 j.val).symm)
  have := hn.1
  have hJ : IsProbabilityMeasure J := hprob
  have tr : MeasurePreserving (Prod.map path fresh) (J.prod ν) ((J.map path).prod L) :=
    (show MeasurePreserving path J (J.map path) from ⟨mp,rfl⟩).prod ⟨mf,hf⟩
  let V := fun (x : X) (i : Fin (n+1)) => G.score i.val (w i.val) x - G.threshold i.val
  let m := fun (i : Fin (n+1)) => 2*g.t i.val
  have eq (z : JumpSeed × (ℕ → ℝ)) (x : X) (i : Fin (n+1)) :
      G.hit x (w,z) i.val ↔ 0 ≤ V x i + m i * fresh z.2 i - path z.1 i.val 0 := by
    simp only [Trials.hit,V,m,g,fresh,path]
    constructor <;> intro h <;> linarith
  have event (x : X) : {z | (w,z) ∈ G.first x n} =
      Prod.map path fresh ⁻¹' slices (V x) m n true := by
    ext z
    change (G.hit x (w,z) n ∧ ∀ i < n, ¬ G.hit x (w,z) i) ↔
      ∀ j : Fin (n+1), tests n true j.val (V x j + m j * fresh z.2 j - path z.1 j.val 0)
    constructor
    · rintro ⟨hit,pre⟩ j
      refine ⟨fun hj => lt_of_not_ge fun h => pre j.val hj ((eq z x j).mpr h), ?_⟩
      intro h
      rw [← eq z x j,h]
      simp [hit]
    · intro h
      exact ⟨(eq z x (Fin.last n)).mpr (((h _).2 rfl).mpr rfl),
        fun i hi hit => not_lt.mpr ((eq z x ⟨i,Nat.lt_succ_of_lt hi⟩).mp hit)
          ((h ⟨i,Nat.lt_succ_of_lt hi⟩).1 hi)⟩
  change ex (-(2 * G.Δ / g.t n)) * (J.prod ν) {z | (w,z) ∈ G.first x n} ≤
    (J.prod ν) {z | (w,z) ∈ G.first x' n}
  rw [event,event,tr.measure_preimage (mslice ..).nullMeasurableSet,
    tr.measure_preimage (mslice ..).nullMeasurableSet]
  apply slice_bound n le_rfl true G.Δ G.pos (V x) (V x') (fun _ => 1) m (fun _ => zero_lt_one)
    (fun i => mul_pos (by norm_num) (g.pos _)) g (by simp [m]) _ _ hpath
  intro i
  simp only [V,sub_sub_sub_cancel_right]
  exact hs _ _ _ _ hx

