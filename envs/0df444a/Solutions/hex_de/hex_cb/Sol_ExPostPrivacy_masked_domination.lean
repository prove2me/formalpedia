-- Prove2me | solution 1 for ExPostPrivacy.masked_domination
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-12T05:08:38.923452+00:00
-- url     : https://prove2.me/submissions/84b6dbbb-20ce-4137-baa4-fe2f3384dced

import Definitions.hex_b8.hex_21.Def_ExPostPrivacy_Accounting
open MeasureTheory ProbabilityTheory PrivInfoHier.Main ExPostPrivacy
open scoped ENNReal NNReal ProbabilityTheory

noncomputable section
variable {X R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

private theorem first_law (P : Process X R Y) (A : RequestStrategy R Y) (x : X) :
    (interLaw P A x).map (fun w => w 0) = roundKernel P A x 0 isEmptyElim := by
  let m := roundKernel P A x 0 isEmptyElim
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => R × Y)
  have hh : (interLaw P A x).map (Preorder.frestrictLe 0) = m.map e.symm := by
    unfold interLaw Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp]
  have he : e ∘ (Preorder.frestrictLe 0 : Path R Y → _) = fun w => w 0 := by
    funext w
    change w (default : Finset.Iic (0 : ℕ)).val = _
    congr 1
  rw [← he, ← Measure.map_map e.measurable (by fun_prop), hh]
  exact e.symm.map_symm_map

private def roundAvg (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (w : Path R Y) :=
  ∫⁻ z, F (Function.update w n z) ∂roundKernel P A x n (fun i => w i.val)

private theorem roundAvg_meas (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F) :
    Measurable (roundAvg P A x n F) := by
  let h := fun (w : Path R Y) (i : Fin n) => w i.val
  have hh : Measurable h := measurable_pi_lambda _ fun i => measurable_pi_apply _
  let K := (roundKernel P A x n).comap h hh
  have ht : Measurable (fun p : Path R Y × (R × Y) => F (Function.update p.1 n p.2)) :=
    hF.comp measurable_update'
  exact Measurable.lintegral_kernel_prod_right' (κ := K) ht

private theorem round_disintegrate (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w') :
    (∫⁻ w, F w ∂interLaw P A x) =
      ∫⁻ w, roundAvg P A x n F w ∂interLaw P A x := by
  let μ := interLaw P A x
  have hμ : IsProbabilityMeasure μ := by unfold μ interLaw; infer_instance
  cases n with
  | zero =>
    let G := fun z : R × Y => F (fun _ => z)
    have hG : Measurable G := hF.comp (measurable_pi_lambda _ fun _ => measurable_id)
    have hG' : F = fun w => G (w 0) := funext fun w => hdep w _ (fun i hi => by
      rw [Nat.eq_zero_of_le_zero hi])
    have hK (w : Path R Y) : roundAvg P A x 0 F w =
        ∫⁻ z, G z ∂roundKernel P A x 0 isEmptyElim := by
      unfold roundAvg
      rw [show (fun i : Fin 0 => w i.val) = (isEmptyElim : Hist R Y 0) from Subsingleton.elim _ _]
      apply lintegral_congr
      intro z
      exact hdep _ _ (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, Function.update_self])
    have : IsProbabilityMeasure (interLaw P A x) := hμ
    simp_rw [hK]
    rw [lintegral_const, measure_univ, mul_one, ← first_law P A x,
       lintegral_map hG (measurable_pi_apply 0), hG']
  | succ n =>
    let H := Finset.Iic n → R × Y
    let pre : Path R Y → H := Preorder.frestrictLe n
    have hpre : Measurable pre := measurable_pi_lambda _ fun i => measurable_pi_apply _
    let K := stepKernel P A x n
    have he : (μ.map pre) ⊗ₘ K = μ.map (fun w => (pre w, w (n+1))) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => R × Y) (κ := stepKernel P A x)
        (μ₀ := roundKernel P A x 0 isEmptyElim) (a := n)
    let fill := fun (p : H × (R × Y)) i => if hi : i ≤ n then
        p.1 ⟨i,Finset.mem_Iic.mpr hi⟩ else p.2
    have hf : Measurable fill := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ≤ n
      · simp only [fill,dif_pos hi]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [fill,dif_neg hi]
        exact measurable_snd
    let G := F ∘ fill
    have hG : Measurable G := hF.comp hf
    have hval (w : Path R Y) (z : R × Y) : G (pre w,z) = F (Function.update w (n+1) z) := by
      apply hdep
      intro i hi
      by_cases hl : i ≤ n
      · simp only [fill,dif_pos hl,Function.update_of_ne (show i ≠ n+1 by omega)]
        rfl
      · have : i = n+1 := by omega
        subst i
        simp [fill]
    have hEq := Measure.lintegral_compProd (μ := μ.map pre) (κ := K) hG
    rw [he, lintegral_map hG (hpre.prodMk (measurable_pi_apply _)),
      lintegral_map (Measurable.lintegral_kernel_prod_right' (κ := K) hG) hpre] at hEq
    simp_rw [hval,Function.update_eq_self] at hEq
    exact hEq

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem admit_congr {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    {n : ℕ} (w v : Path R Y) (he : ∀ i, i < n → w i = v i)
    (hr : (w n).1 = (v n).1) : allowed g n w ↔ allowed g n v := by
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply hp
  apply Prod.ext
  · exact funext (fun j => he j.val (j.isLt.trans_le hi))
  rcases hi.eq_or_lt with h|h
  · subst i
    exact hr
  exact congrArg Prod.fst (he i h)

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem mask_congr {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    {n : ℕ} (w v : Path R Y) (he : ∀ i, i < n → w i = v i) :
    ∀ i, i < n → mask g w i = mask g v i := by
  intro i hi
  have ha := admit_congr hp (n := i) w v (fun j hj => he j (hj.trans hi))
    (congrArg Prod.fst (he i hi))
  by_cases hw : allowed g i w
  · simp only [mask,if_pos hw,if_pos (ha.mp hw),he i hi]
  · simp only [mask,if_neg hw,if_neg (mt ha.mpr hw)]

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem mask_update {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (w : Path R Y) (n : ℕ) (z : R × Y) :
    ∀ i, i < n → mask g (Function.update w n z) i = mask g w i :=
  mask_congr hp _ _ (fun _i hi => Function.update_of_ne hi.ne _ _)

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem masked_previous {g : Gate R Y}
    {n : ℕ} {w v : Path R Y} (he : ∀ i, i < n → mask g w i = mask g v i)
    (ha : allowed g n w) :
    (∀ i, i < n → w i = v i) := by
  intro i hi
  have hx : allowed g i w := fun j hj => ha j (hj.trans hi.le)
  have hh := he i hi
  by_cases hv : allowed g i v <;> simp [mask,hx,hv] at hh
  exact hh

private theorem roundAvg_dep (P : Process X R Y) (A : RequestStrategy R Y) (x : X)
    {g : Gate R Y} (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (n : ℕ) {F : Path R Y → ℝ≥0∞}
    (hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w') :
    ∀ w w', (∀ i, i < n → mask g w i = mask g w' i) →
      roundAvg P A x n F w = roundAvg P A x n F w' := by
  intro w v he
  have hpre (z z' : R × Y) :
      ∀ i, i < n → mask g (Function.update w n z) i = mask g (Function.update v n z') i :=
    fun i hi => (mask_update hp w n z i hi).trans
      ((he i hi).trans (mask_update hp v n z' i hi).symm)
  by_cases hh : ∀ i, i < n → w i = v i
  · have hhist : (fun i : Fin n => w i.val) = fun i : Fin n => v i.val :=
      funext fun i => hh _ i.isLt
    unfold roundAvg
    rw [hhist]
    apply lintegral_congr
    intro z
    apply hdep
    apply mask_congr hp
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
    · simp
    · simp [Function.update_of_ne hl.ne,hh i hl]
  · have hsame (z z' : R × Y) : F (Function.update w n z) = F (Function.update v n z') := by
      have hw := hpre z z'
      apply hdep
      intro i hi
      by_cases hl : i < n
      · exact hw _ hl
      have : i = n := by omega
      subst i
      have hdiff : ¬ ∀ j, j < n → Function.update w n z j = Function.update v n z' j := by
        intro h
        exact hh fun j hj => by simpa [Function.update_of_ne hj.ne] using h j hj
      have hn : ¬ allowed g n (Function.update w n z) :=
        fun h => hdiff (masked_previous hw h)
      have hn' : ¬ allowed g n (Function.update v n z') :=
        fun h => hdiff (fun j hj => (masked_previous (fun i hi => (hw i hi).symm) h j hj).symm)
      simp [mask,hn,hn']
    have hw (z : R × Y) : F (Function.update w n z) = F (Function.update v n (w n)) :=
      hsame _ _
    have hv (z : R × Y) : F (Function.update v n z) = F (Function.update v n (w n)) :=
      (hsame (w n) z).symm.trans (hsame _ _)
    unfold roundAvg
    simp_rw [hw,hv]
    simp

open Classical in
private def spent (d : Rate R Y) (g : Gate R Y) (n : ℕ) (w : Path R Y) : ℝ :=
  ∑ i ∈ Finset.range n, if allowed g i w then d.val i (context i w) else 0

private def weight (d : Rate R Y) (g : Gate R Y) (n : ℕ) (w : Path R Y) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - spent d g n w)

private theorem spent_nonneg (d : Rate R Y) (g : Gate R Y) (n : ℕ) (w : Path R Y) :
    0 ≤ spent d g n w := by
  unfold spent
  apply Finset.sum_nonneg
  intro i _
  split
  · exact d.pos _ _
  · exact le_rfl

private theorem spent_le {d : Rate R Y} {g : Gate R Y} {δ : ℝ} (hd : 0 ≤ δ)
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ) (n : ℕ) (w : Path R Y) :
    spent d g n w ≤ δ := by
  induction n with
  | zero => simpa [spent] using hd
  | succ n ih =>
    by_cases ha : allowed g n w
    · apply le_trans _ (hq n w ha)
      unfold spent quote
      apply Finset.sum_le_sum
      intro i hi
      split
      · exact le_rfl
      · exact d.pos _ _
    · simpa [spent,Finset.sum_range_succ,ha] using ih

private theorem weight_meas (d : Rate R Y) {g : Gate R Y} (n : ℕ)
    (hm : ∀ n, MeasurableSet {w | g n w}) : Measurable (weight d g n) := by
  have hs : Measurable (spent d g n) := by
    apply Finset.measurable_fun_sum
    intro i _
    have ha : MeasurableSet {w | allowed g i w} := by
      simp only [allowed, Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => hm j
    have hc : Measurable (context (R := R) (Y := Y) i) :=
      (measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)).prodMk (measurable_pi_apply i).fst
    exact Measurable.ite ha ((d.meas i).comp hc) measurable_const
  exact (measurable_const.sub hs).ennreal_ofReal

private theorem spent_dep (d : Rate R Y) {g : Gate R Y}
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (n : ℕ) {w v : Path R Y} (he : ∀ i, i < n → w i = v i) :
    spent d g n w = spent d g n v := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hr := congrArg Prod.fst (he i h)
  have hc : context i w = context i v :=
    Prod.ext (funext fun j => he j.val (j.isLt.trans h)) hr
  have ha := admit_congr hp (n := i) w v (fun j hj => he j (hj.trans h)) hr
  by_cases hw : allowed g i w
  · simp only [if_pos hw,if_pos (ha.mp hw),hc]
  · simp only [if_neg hw,if_neg (mt ha.mpr hw)]

omit [MeasurableSpace R] [MeasurableSpace Y] in
private theorem context_update (w : Path R Y) (n : ℕ) (z : R × Y) :
    context n (Function.update w n z) = ((fun i => w i.val),z.1) := by
  apply Prod.ext
  · exact funext fun i => Function.update_of_ne i.isLt.ne _ _
  · simp [context]

private theorem budget_round_le (P H : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (d : Rate R Y) {g : Gate R Y} {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ)
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      ENNReal.ofReal (1 - d.val n h) • (H.rule n h).law x ≤ (P.rule n h).law x)
    (n : ℕ) {F : Path R Y → ℝ≥0∞} (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w')
    (hm : ∀ n, MeasurableSet {w | g n w}) (w : Path R Y) :
    roundAvg H A x n (fun v => weight d g (n+1) v * F v) w ≤
      weight d g n w * roundAvg P A x n F w := by
  have := A.isMarkov n
  unfold roundAvg roundKernel
  rw [Kernel.lintegral_compProd _ _ _
      (f := fun z => weight d g (n+1) (Function.update w n z) * F (Function.update w n z))
      (((weight_meas d (n+1) hm).mul hF).comp (measurable_update w)),
    Kernel.lintegral_compProd _ _ _ (f := fun z => F (Function.update w n z)) (hF.comp (measurable_update w)),
    ← lintegral_const_mul' _ _ (show weight d g n w ≠ ∞ from ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro r
  let h : Hist R Y n × R := ((fun i => w i.val),r)
  let u := fun y : Y => Function.update w n (r,y)
  have hu (y : Y) : context n (u y) = h := context_update w _ _
  have had (y : Y) : allowed g n (u y) ↔ allowed g n (u (w n).2) :=
    admit_congr hp _ _ (fun i hi => by simp [u,Function.update_of_ne hi.ne]) (by simp [u])
  have hcost (y : Y) : spent d g n (u y) = spent d g n w :=
    spent_dep d hp n (fun i hi => Function.update_of_ne hi.ne _ _)
  change (∫⁻ y, weight d g (n+1) (u y) * F (u y) ∂(H.rule n h).law x) ≤
    weight d g n w * ∫⁻ y, F (u y) ∂(P.rule n h).law x
  by_cases ha : allowed g n (u (w n).2)
  · have hdw := hs n _ ha
    rw [hu] at hdw
    let q := ENNReal.ofReal (1-d.val n h)
    have hwt (y : Y) : weight d g (n+1) (u y) ≤ weight d g n w * q := by
      have hz : spent d g (n+1) (u y) = spent d g n w + d.val n h := by
        rw [← hcost y]
        simp only [spent,Finset.sum_range_succ,if_pos ((had y).mpr ha),hu]
      unfold weight q
      rw [hz, ← ENNReal.ofReal_mul (sub_nonneg.mpr ((spent_le hd hq n w).trans hd'))]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg (spent_nonneg d g n w) (d.pos n h)]
    calc
      _ ≤ ∫⁻ y, weight d g n w * q * F (u y) ∂(H.rule n h).law x :=
        lintegral_mono fun y => mul_le_mul_left (hwt y) _
      _ = weight d g n w * ∫⁻ y, F (u y) ∂q • (H.rule n h).law x := by
        rw [lintegral_const_mul' (weight d g n w * q) (fun y => F (u y))
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
          lintegral_smul_measure,smul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_right (lintegral_mono' hdw le_rfl) _
  · have hr (y : Y) : ¬ allowed g n (u y) := mt (had y).mp ha
    have hwt (y : Y) : weight d g (n+1) (u y) = weight d g n w := by
      unfold weight
      rw [← hcost y]
      simp only [spent,Finset.sum_range_succ,if_neg (hr y),add_zero]
    have he (y : Y) : F (u y) = F (u (w n).2) := by
      apply hdep
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · subst i
        simp [mask,hr]
      exact (mask_update hp w n (r,y) i h).trans (mask_update hp w n (r,(w n).2) i h).symm
    have := (H.rule n h).isProb x
    have := (P.rule n h).isProb x
    simp_rw [hwt]
    have he' : (fun y => F (u y)) = fun _ => F (u (w n).2) := funext he
    simp only [show (fun y => weight d g n w * F (u y)) =
        (fun _ => weight d g n w * F (u (w n).2)) by exact funext fun y => congrArg _ (he y),
      he',lintegral_const,measure_univ,mul_one,le_refl]

private theorem integral_le (P H : Process X R Y) (A : RequestStrategy R Y) (x : X)
    (d : Rate R Y) (g : Gate R Y) (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ)
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      ENNReal.ofReal (1 - d.val n h) • (H.rule n h).law x ≤ (P.rule n h).law x)
    (n : ℕ) (F : Path R Y → ℝ≥0∞) (hF : Measurable F)
    (hdep : ∀ w w', (∀ i, i < n → mask g w i = mask g w' i) → F w = F w') :
    (∫⁻ w, weight d g n w * F w ∂interLaw H A x) ≤
      ∫⁻ w, F w ∂interLaw P A x := by
  induction n generalizing F with
  | zero =>
    have : IsProbabilityMeasure (interLaw H A x) := by unfold interLaw; infer_instance
    obtain ⟨u⟩ := nonempty_of_isProbabilityMeasure (interLaw H A x)
    have he : F = fun _ => F u :=
      funext fun w => hdep w u (by intro i hi; omega)
    have : IsProbabilityMeasure (interLaw P A x) := by unfold interLaw; infer_instance
    rw [he]
    simp [weight,spent]
  | succ n ih =>
    have hf' : ∀ w w', (∀ i, i ≤ n → w i = w' i) → F w = F w' := by
      intro w w' h
      exact hdep _ _ (mask_congr hp _ _ (fun i hi => h i (Nat.le_of_lt_succ hi)))
    have hw' : ∀ w w', (∀ i, i ≤ n → w i = w' i) →
        weight d g (n+1) w * F w = weight d g (n+1) w' * F w' := by
      intro w w' h
      unfold weight
      rw [spent_dep d hp (n+1) (w := w) (v := w') (fun i hi => h i (Nat.le_of_lt_succ hi)),hf' _ _ h]
    rw [round_disintegrate H A x n (F := fun v => weight d g (n+1) v * F v)
      ((weight_meas d _ hm).mul hF) hw',
      round_disintegrate P A x n hF hf']
    exact (lintegral_mono (budget_round_le P H A x d hd hd' hp hq hs n hF hdep hm)).trans
      (ih _ (roundAvg_meas P A x n hF) (roundAvg_dep P A x hp n hdep))

open scoped symmDiff in
private theorem cylinder_domination {Z : Type} [MeasurableSpace Z]
    (P Q : Measure (ℕ → Z)) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ (n : ℕ) (S : Set (Finset.Iic n → Z)), MeasurableSet S →
      P (cylinder (Finset.Iic n) S) ≤ Q (cylinder (Finset.Iic n) S)) : P ≤ Q := by
  apply Measure.le_iff.mpr
  intro S hS
  apply ENNReal.le_of_forall_pos_le_add
  intro η hη _
  have hcover : ∃ D : Set (Set (ℕ → Z)), D.Countable ∧ D ⊆ measurableCylinders (fun _ => Z) ∧
      (P + Q) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨T,hT,hd⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hS
    (ENNReal.coe_pos.mpr hη)
  have ht : P T ≤ Q T := by
    rw [measurableCylinders_nat] at hT
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hT
    obtain ⟨n,U,hU,rfl⟩ := hT
    exact h n U hU
  have h₁ : S ⊆ T ∪ (T ∆ S) := by
    intro w hw
    simp only [Set.mem_union, Set.mem_symmDiff]
    tauto
  have h₂ : T ⊆ S ∪ (T ∆ S) := by
    intro w hw
    simp only [Set.mem_union, Set.mem_symmDiff]
    tauto
  have hq : Q T ≤ Q S + Q (T ∆ S) := (measure_mono h₂).trans (measure_union_le _ _)
  calc
    P S ≤ P T + P (T ∆ S) := (measure_mono h₁).trans (measure_union_le _ _)
    _ ≤ Q S + Q (T ∆ S) + P (T ∆ S) := add_le_add_left (ht.trans hq) _
    _ = Q S + (P + Q) (T ∆ S) := by rw [Measure.add_apply]; ac_rfl
    _ ≤ _ := add_le_add_right hd.le _

end

theorem solution {X R Y : Type} [MeasurableSpace R] [StandardBorelSpace R]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P H : Process X R Y)
    (A : RequestStrategy R Y) (x : X) (d : Rate R Y) (g : Gate R Y)
    (δ : ℝ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hm : ∀ n, MeasurableSet {w | g n w})
    (hp : ∀ n w w', context n w = context n w' → (g n w ↔ g n w'))
    (hq : ∀ n w, allowed g n w → quote d n w ≤ δ)
    (hs : ∀ n w, allowed g n w →
      let h := context n w
      ENNReal.ofReal (1 - d.val n h) • (H.rule n h).law x ≤ (P.rule n h).law x) :
    ENNReal.ofReal (1 - δ) • output H A g x ≤ output P A g x := by
  classical
  have hmask : Measurable (mask g) := by
    apply measurable_pi_lambda
    intro n
    have hset : MeasurableSet {w | allowed g n w} := by
      simp only [allowed, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm i
    exact Measurable.ite hset (measurable_inl.comp (measurable_pi_apply n)) measurable_const
  have hprob (U : Process X R Y) : IsProbabilityMeasure (output U A g x) := by
    have : IsProbabilityMeasure (interLaw U A x) := by unfold interLaw; infer_instance
    exact Measure.isProbabilityMeasure_map hmask.aemeasurable
  have hfin : IsFiniteMeasure (ENNReal.ofReal (1 - δ) • output H A g x) :=
    (output H A g x).smul_finite ENNReal.ofReal_ne_top
  apply cylinder_domination
  intro n S hS
  let B : Set (ℕ → ((R × Y) ⊕ Unit)) := cylinder (Finset.Iic n) S
  let E := mask g ⁻¹' B
  let F := E.indicator (fun _ => (1 : ℝ≥0∞))
  have hB : MeasurableSet B := measurable_pi_lambda _ (fun i : Finset.Iic n => measurable_pi_apply i.val) hS
  have hE : MeasurableSet E := hmask hB
  have hF : Measurable F := measurable_const.indicator hE
  have hdep : ∀ w w', (∀ i, i < n+1 → mask g w i = mask g w' i) → F w = F w' := by
    intro w w' h
    have he : (Finset.Iic n).restrict (mask g w) = (Finset.Iic n).restrict (mask g w') :=
      funext fun i => h i.val (Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property))
    have hiff : w ∈ E ↔ w' ∈ E := by simp only [E,B,cylinder,Set.mem_preimage,he]
    by_cases hw : w ∈ E
    · simp [F,hw,hiff.mp hw]
    · simp [F,hw,mt hiff.mpr hw]
  have h := integral_le P H A x d g δ hd hd' hm hp hq hs (n+1) F hF hdep
  have h' : (∫⁻ w, ENNReal.ofReal (1-δ) * F w ∂interLaw H A x) ≤
      ∫⁻ w, F w ∂interLaw P A x := by
    apply le_trans _ h
    apply lintegral_mono
    intro w
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (sub_le_sub_left (spent_le hd hq (n+1) w) 1)) _
  rw [lintegral_const_mul _ hF] at h'
  unfold F at h'
  rw [lintegral_indicator hE, lintegral_indicator hE] at h'
  rw [Measure.smul_apply, smul_eq_mul, output, output,
    Measure.map_apply hmask hB, Measure.map_apply hmask hB]
  simpa using h'
