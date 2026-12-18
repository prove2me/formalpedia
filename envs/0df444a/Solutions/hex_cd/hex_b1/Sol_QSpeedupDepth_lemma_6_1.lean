-- Prove2me | solution 1 for QSpeedupDepth.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:02:44.587869+00:00
-- url     : https://prove2.me/submissions/121133b6-31bd-4c03-99c1-fb225a6a1694

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Theorems.hex_47.hex_3e.Thm_TalagrandConc1995_thm4_1_1_convex_hull_faithful
import Theorems.hex_50.hex_8c.Thm_QSpeedupDepth_proposition_B_1

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open QSpeedupDepth

namespace C64

open MeasureTheory

/-- the uniform probability measure on `Bool` -/
noncomputable def μB : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure μB := by unfold μB; infer_instance

lemma μB_singleton (b : Bool) : μB {b} = 2⁻¹ := by
  unfold μB
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b), PMF.uniformOfFintype_apply]
  simp

lemma P_singleton (N : ℕ) (x : Cube N) :
    Measure.pi (fun _ : Fin N => μB) {x} = (2⁻¹ : ENNReal) ^ N := by
  have : ({x} : Set (Cube N)) = Set.pi Set.univ (fun i => {x i}) := by
    ext y; simp [funext_iff]
  rw [this, Measure.pi_pi]
  simp [μB_singleton]

lemma P_set (N : ℕ) (S : Set (Cube N)) :
    (Measure.pi (fun _ : Fin N => μB) S).toReal = prX (fun x => x ∈ S) := by
  classical
  have hS : S = ↑(Finset.univ.filter (· ∈ S)) := by ext; simp
  rw [hS, ← sum_measure_singleton]
  rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  simp only [P_singleton]
  unfold prX
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.setOf_mem_eq]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

lemma cs_sqrt {N : ℕ} (w s : Fin N → ℝ) :
    ∑ i, w i * s i ≤ Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, s i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w s
  have h1 : ∑ i, w i * s i ≤ |∑ i, w i * s i| := le_abs_self _
  rw [← Real.sqrt_sq_eq_abs] at h1
  refine h1.trans ?_
  rw [← Real.sqrt_mul (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
  exact Real.sqrt_le_sqrt h

/-- the all-ones vector lies in `U_A(x)` -/
lemma ones_mem_U {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (x : Cube N) :
    (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.U A x := by
  obtain ⟨y, hy⟩ := hA
  exact ⟨fun i => Or.inr rfl, y, hy, fun i h => absurd h one_ne_zero⟩

lemma fc_ne_top {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (x : Cube N) :
    TalagrandConc.ConvexHull.fc A x ≠ ⊤ := by
  have hmem : (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x :=
    subset_convexHull ℝ _ (ones_mem_U A hA x)
  have : TalagrandConc.ConvexHull.fc A x ≤ ENNReal.ofReal (Real.sqrt (∑ i : Fin N, (1 : ℝ) ^ 2)) := by
    unfold TalagrandConc.ConvexHull.fc
    exact iInf₂_le _ hmem
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

lemma dist_le_fc {N : ℕ} (A : Set (Cube N)) (hA : A.Nonempty) (w : Fin N → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (x : Cube N) :
    distWSet w x A ≤ Real.sqrt (∑ i, w i ^ 2) * (TalagrandConc.ConvexHull.fc A x).toReal := by
  set d := distWSet w x A with hd
  set K := Real.sqrt (∑ i, w i ^ 2) with hK
  -- d is below the linear functional on V
  have hbdd : BddBelow ((fun y => distW w x y) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    exact Finset.sum_nonneg (fun i _ => hw0 i)
  have hU : TalagrandConc.ConvexHull.U A x ⊆ {s | d ≤ ∑ i, w i * s i} := by
    rintro u ⟨hu01, y, hy, hu⟩
    show d ≤ ∑ i, w i * u i
    have h1 : d ≤ distW w x y := csInf_le hbdd ⟨y, hy, rfl⟩
    refine h1.trans ?_
    unfold distW delta
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hne
    · have : u i = 1 := by
        rcases hu01 i with h | h
        · exact absurd (hu i h) hne
        · exact h
      rw [this, mul_one]
    · rcases hu01 i with h | h <;> rw [h] <;> simp [hw0 i]
  have hconv : Convex ℝ {s : Fin N → ℝ | d ≤ ∑ i, w i * s i} := by
    intro a ha b hb α β hα hβ hαβ
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, w i * (α * a i + β * b i) = α * ∑ i, w i * a i + β * ∑ i, w i * b i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this]
    have e : α * d + β * d = d := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hα, mul_le_mul_of_nonneg_left hb hβ]
  have hV : ∀ s ∈ TalagrandConc.ConvexHull.V A x, d ≤ K * Real.sqrt (∑ i, s i ^ 2) := by
    intro s hs
    have h1 : d ≤ ∑ i, w i * s i := convexHull_min hU hconv hs
    exact h1.trans (cs_sqrt w s)
  have hfin := fc_ne_top A hA x
  rcases (Real.sqrt_nonneg (∑ i, w i ^ 2)).lt_or_eq with hKpos | hK0
  · have h2 : ENNReal.ofReal (d / K) ≤ TalagrandConc.ConvexHull.fc A x := by
      unfold TalagrandConc.ConvexHull.fc
      apply le_iInf₂
      intro s hs
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hKpos]
      have := hV s hs
      linarith
    have h3 := (ENNReal.ofReal_le_iff_le_toReal hfin).mp h2
    rw [div_le_iff₀ hKpos] at h3
    linarith
  · have hmem : (fun _ => (1 : ℝ)) ∈ TalagrandConc.ConvexHull.V A x :=
      subset_convexHull ℝ _ (ones_mem_U A hA x)
    have := hV _ hmem
    have hK0' : K = 0 := by rw [hK]; exact hK0.symm
    rw [hK0'] at this ⊢
    simp only [zero_mul] at this ⊢
    exact this

end C64

namespace C64

lemma prX_eq_zero {N : ℕ} (P : Cube N → Prop) (h : ∀ x, ¬ P x) : prX P = 0 := by
  unfold prX; simp [h]

lemma prX_mul_le {N : ℕ} (P : Cube N → Prop) (g : Cube N → ℝ) (a : ℝ) (hg0 : ∀ x, 0 ≤ g x)
    (hP : ∀ x, P x → a ≤ g x) : prX P * a ≤ ∑ x, g x / 2 ^ N := by
  classical
  unfold prX
  calc ((Finset.univ.filter P).card : ℝ) / 2 ^ N * a = ∑ x ∈ Finset.univ.filter P, a / 2 ^ N := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ Finset.univ.filter P, g x / 2 ^ N := by
        apply Finset.sum_le_sum
        intro x hx
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact hP x (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x, g x / 2 ^ N := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x _ _; exact div_nonneg (hg0 x) (by positivity)

end C64

open MeasureTheory C64 in
theorem C64.talagrand_cor : ∀ (N : ℕ) (A : Set (Cube N)) (W : Cube N → Fin N → ℝ),
    (∀ x i, 0 ≤ W x i) → ∀ t : ℕ, (∀ x, ∑ i, W x i ≤ t) → ∀ γ ε : ℝ, 0 < γ → 0 < ε →
      prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤
        Real.exp (-(1 / 4 * ε ^ 2 / (γ * t))) := by
  intro N A W hW0 t ht γ ε hγ hε
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have : prSet A = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · have hE : prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) = 0 := by
      apply prX_eq_zero
      rintro x ⟨_, hdist⟩
      have hz : ∀ i, W x i = 0 := by
        intro i
        have h1 := ht x
        rw [ht0] at h1; push_cast at h1
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hW0 x i)).mp
          (le_antisymm h1 (Finset.sum_nonneg (fun i _ => hW0 x i))) i (Finset.mem_univ _)
      have : distWSet (W x) x A = 0 := by
        unfold distWSet distW
        have hf : (fun y => ∑ i ∈ delta x y, W x i) = fun _ => (0 : ℝ) := by
          funext y; simp [hz]
        rw [hf, hA.image_const, csInf_singleton]
      linarith
    rw [hE, mul_zero]; exact (Real.exp_pos _).le
  -- main case
  set P := Measure.pi (fun _ : Fin N => μB) with hP
  have hT := (TalagrandConc1995.thm4_1_1_convex_hull_faithful μB A (MeasurableSet.of_discrete)
    (Measurable.of_discrete)).1
  rw [← hP, lintegral_fintype] at hT
  simp only [hP, P_singleton] at hT
  set g : Cube N → ℝ := fun x => Real.exp ((TalagrandConc.ConvexHull.fc A x).toReal ^ 2 / 4) with hg
  have hg0 : ∀ x, 0 < g x := fun x => Real.exp_pos _
  -- prSet A is positive
  have hPA : (P A).toReal = prSet A := P_set N A
  have hprA : 0 < prSet A := by
    obtain ⟨y, hy⟩ := hA
    unfold prSet prX
    apply div_pos _ (by positivity)
    exact_mod_cast Finset.card_pos.mpr ⟨y, by simp [hy]⟩
  have hPA0 : P A ≠ 0 := by
    intro h; rw [h] at hPA; simp at hPA; linarith
  have hreal : ∑ x, g x / 2 ^ N ≤ 1 / prSet A := by
    have h1 := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hPA0) hT
    rw [ENNReal.toReal_inv, hPA, ENNReal.toReal_sum (fun x _ => by
      apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top; simp)] at h1
    rw [one_div]
    refine le_trans (le_of_eq ?_) h1
    apply Finset.sum_congr rfl
    intro x _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg0 x).le, ENNReal.toReal_pow, ENNReal.toReal_inv]
    simp [hg, div_eq_mul_inv]
  -- the event forces a large value of g
  set a := Real.exp (ε ^ 2 / (4 * (γ * t))) with ha
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hgt : 0 < γ * t := mul_pos hγ htR
  have hev : ∀ x, ((∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) → a ≤ g x := by
    rintro x ⟨hle, hdist⟩
    have h1 := dist_le_fc A hA (W x) (hW0 x) x
    set F := (TalagrandConc.ConvexHull.fc A x).toReal with hF
    have hF0 : 0 ≤ F := ENNReal.toReal_nonneg
    have hS : ∑ i, W x i ^ 2 ≤ γ * t := by
      calc ∑ i, W x i ^ 2 = ∑ i, W x i * W x i := by congr 1; ext i; ring
        _ ≤ ∑ i, γ * W x i := Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (hle i) (hW0 x i))
        _ = γ * ∑ i, W x i := by rw [Finset.mul_sum]
        _ ≤ γ * t := mul_le_mul_of_nonneg_left (ht x) hγ.le
    have h2 : Real.sqrt (∑ i, W x i ^ 2) ≤ Real.sqrt (γ * t) := Real.sqrt_le_sqrt hS
    have h3 : ε ≤ Real.sqrt (γ * t) * F := by
      calc ε ≤ distWSet (W x) x A := hdist
        _ ≤ Real.sqrt (∑ i, W x i ^ 2) * F := h1
        _ ≤ Real.sqrt (γ * t) * F := mul_le_mul_of_nonneg_right h2 hF0
    have h4 : ε ^ 2 ≤ (γ * t) * F ^ 2 := by
      have h5 : ε ^ 2 ≤ (Real.sqrt (γ * t) * F) ^ 2 := by
        exact pow_le_pow_left₀ hε.le h3 2
      rw [mul_pow, Real.sq_sqrt hgt.le] at h5
      exact h5
    show Real.exp (ε ^ 2 / (4 * (γ * t))) ≤ Real.exp (F ^ 2 / 4)
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- counting
  have hcount : prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) * a ≤ 1 / prSet A :=
    (prX_mul_le _ g a (fun x => (hg0 x).le) hev).trans hreal
  have ha0 : 0 < a := Real.exp_pos _
  have hfinal : prSet A * prX (fun x => (∀ i, W x i ≤ γ) ∧ ε ≤ distWSet (W x) x A) ≤ 1 / a := by
    rw [le_div_iff₀ ha0]
    have := mul_le_mul_of_nonneg_left hcount hprA.le
    rw [mul_one_div_cancel hprA.ne'] at this
    linarith
  refine hfinal.trans (le_of_eq ?_)
  rw [ha, one_div, ← Real.exp_neg]
  congr 1
  field_simp

namespace L62

variable {N t d : ℕ}

lemma phase_norm {anc : ℕ} (x : Cube N) (b : QBasis N t anc) : ‖phase x b‖ = 1 := by
  unfold phase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro j _
  split_ifs <;> simp

lemma phase_eq {anc : ℕ} (x y : Cube N) (b : QBasis N t anc) (h : ∀ i ∈ qset b, x i = y i) :
    phase x b = phase y b := by
  unfold phase
  apply Finset.prod_congr rfl
  intro j _
  have : x (b.1 j).1 = y (b.1 j).1 := h _ (by unfold qset; simp)
  rw [this]

lemma oracle_apply {anc : ℕ} (x : Cube N) (v : QState N t anc) (b : QBasis N t anc) :
    (oracle x v) b = phase x b * v b := rfl

lemma oracle_norm {anc : ℕ} (x : Cube N) (v : QState N t anc) : ‖oracle x v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  rw [oracle_apply, norm_mul, phase_norm, one_mul]

lemma oracle_sub {anc : ℕ} (x : Cube N) (u v : QState N t anc) :
    oracle x u - oracle x v = oracle x (u - v) := by
  ext b
  simp only [PiLp.sub_apply, oracle_apply]
  ring

lemma preAux_norm (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (k : ℕ) (h : k < d), ‖A.preAux x k h‖ = 1
  | 0, h => by
      show ‖A.U ⟨0, h⟩ A.init‖ = 1
      rw [LinearIsometryEquiv.norm_map]; exact A.init_norm
  | k + 1, h => by
      show ‖A.U ⟨k + 1, h⟩ (oracle x (A.preAux x k (Nat.lt_of_succ_lt h)))‖ = 1
      rw [LinearIsometryEquiv.norm_map, oracle_norm]
      exact preAux_norm A x k _

lemma psi_norm (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    ‖A.psi r x‖ = 1 := by
  unfold ParallelQueryAlg.psi
  rw [dif_pos ⟨h1, h2⟩]
  exact preAux_norm A x _ _

lemma final_norm (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x : Cube N) : ‖A.finalState x‖ = 1 := by
  unfold ParallelQueryAlg.finalState
  rw [if_pos hd, oracle_norm]
  exact psi_norm A x d hd le_rfl

lemma acc_le_one (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x : Cube N) : A.acc x ≤ 1 := by
  unfold ParallelQueryAlg.acc
  have h := A.M0_contr (A.finalState x)
  rw [final_norm A hd] at h
  have h0 := norm_nonneg (A.M0 (A.finalState x))
  nlinarith

lemma acc_nonneg (A : ParallelQueryAlg N t d) (x : Cube N) : 0 ≤ A.acc x := by
  unfold ParallelQueryAlg.acc; positivity

lemma card_qset {anc : ℕ} (b : QBasis N t anc) : (qset b).card ≤ t := by
  unfold qset
  exact le_trans Finset.card_image_le (by simp)

/-- the total index weight of a unit vector is at most `t` -/
lemma sum_weights_le {anc : ℕ} (v : QState N t anc) (hv : ‖v‖ = 1) :
    ∑ i : Fin N, ∑ b ∈ Finset.univ.filter (fun b : QBasis N t anc => i ∈ qset b), ‖v b‖ ^ 2 ≤ t := by
  have hsum : ∑ b, ‖v b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv; exact hv
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  have : ∀ b : QBasis N t anc, (∑ i : Fin N, if i ∈ qset b then ‖v b‖ ^ 2 else 0) ≤
      t * ‖v b‖ ^ 2 := by
    intro b
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have : (Finset.univ.filter (fun i => i ∈ qset b)) = qset b := by ext; simp
    rw [this]; exact_mod_cast card_qset b
  calc _ ≤ ∑ b : QBasis N t anc, (t : ℝ) * ‖v b‖ ^ 2 := Finset.sum_le_sum (fun b _ => this b)
    _ = t := by rw [← Finset.mul_sum, hsum, mul_one]

lemma sum_w_le (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    ∑ i, A.w i r x ≤ t := by
  unfold ParallelQueryAlg.w
  exact sum_weights_le _ (psi_norm A x r h1 h2)

lemma w_nonneg (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) : 0 ≤ A.w i r x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- union bound for the hitting projector -/
lemma projHit_sq {anc : ℕ} (B : Finset (Fin N)) (v : QState N t anc) :
    ‖projHit B v‖ ^ 2 ≤
      ∑ i ∈ B, ∑ b ∈ Finset.univ.filter (fun b : QBasis N t anc => i ∈ qset b), ‖v b‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b _
  unfold projHit
  simp only [PiLp.toLp_apply]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    rw [Finset.mem_inter] at hi
    have := Finset.single_le_sum (f := fun i => if i ∈ qset b then ‖v b‖ ^ 2 else 0)
      (fun i _ => by split_ifs <;> positivity) hi.2
    simpa [hi.1] using this
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> positivity)

/-- the last oracle call -/
lemma oracle_step {anc : ℕ} (x y : Cube N) (u v : QState N t anc) :
    ‖oracle x u - oracle y v‖ ≤ ‖u - v‖ + 2 * ‖projHit (delta x y) u‖ := by
  have h1 : ‖oracle x u - oracle y v‖ ≤ ‖oracle x u - oracle y u‖ + ‖oracle y u - oracle y v‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [oracle_sub, oracle_norm] at h1
  have h2 : ‖oracle x u - oracle y u‖ ≤ 2 * ‖projHit (delta x y) u‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b _
    rw [PiLp.sub_apply, oracle_apply, oracle_apply, ← sub_mul, norm_mul, mul_pow]
    unfold projHit
    simp only [PiLp.toLp_apply]
    split_ifs with h
    · have : ‖phase x b - phase y b‖ ≤ 2 := by
        calc ‖phase x b - phase y b‖ ≤ ‖phase x b‖ + ‖phase y b‖ := norm_sub_le _ _
          _ = 2 := by rw [phase_norm, phase_norm]; norm_num
      have h0 := norm_nonneg (phase x b - phase y b)
      have : ‖phase x b - phase y b‖ ^ 2 ≤ 2 ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    · have : phase x b = phase y b := by
        apply phase_eq
        intro i hi
        by_contra hne
        apply h
        exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
      rw [this, sub_self]; simp
  linarith

end L62

namespace L62

variable {N t d : ℕ}

lemma chain (A : ParallelQueryAlg N t d) (x y : Cube N) :
    ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ‖A.psi r x - A.psi r y‖ ≤ 2 * ∑ r' ∈ Finset.Ico 1 r, ‖projHit (delta x y) (A.psi r' x)‖
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => by
      have := (proposition_B_1 N t d A x y).1
      rw [this]; simp
  | r + 2, _, h2 => by
      have hB := ((proposition_B_1 N t d A x y).2.1 (r + 2) (by omega) h2).1
      have ih := chain A x y (r + 1) (by omega) (by omega)
      rw [show r + 2 - 1 = r + 1 by omega] at hB
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ r + 1)]
      linarith

lemma final_chain (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) :
    ‖A.finalState x - A.finalState y‖ ≤
      2 * ∑ r ∈ Finset.Icc 1 d, ‖projHit (delta x y) (A.psi r x)‖ := by
  unfold ParallelQueryAlg.finalState
  rw [if_pos hd, if_pos hd]
  have h1 := oracle_step x y (A.psi d x) (A.psi d y)
  have h2 := chain A x y d hd le_rfl
  have : Finset.Icc 1 d = Finset.Ico 1 (d + 1) := rfl
  rw [this, Finset.sum_Ico_succ_top (by omega : 1 ≤ d)]
  linarith

/-- the total weight vector -/
noncomputable def Wv (A : ParallelQueryAlg N t d) (x : Cube N) : Fin N → ℝ := fun i => A.W i x

lemma dist_lower (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) :
    ‖A.finalState x - A.finalState y‖ ^ 2 ≤ 4 * d * distW (Wv A x) x y := by
  have h1 := final_chain A hd x y
  set a : ℕ → ℝ := fun r => ‖projHit (delta x y) (A.psi r x)‖ with ha
  have hcs : (∑ r ∈ Finset.Icc 1 d, a r) ^ 2 ≤ (Finset.Icc 1 d).card * ∑ r ∈ Finset.Icc 1 d, a r ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.Icc 1 d).card : ℝ) = d := by simp
  have hproj : ∀ r ∈ Finset.Icc 1 d, a r ^ 2 ≤ ∑ i ∈ delta x y, A.w i r x := by
    intro r _
    exact projHit_sq (delta x y) (A.psi r x)
  have hsum : ∑ r ∈ Finset.Icc 1 d, a r ^ 2 ≤ distW (Wv A x) x y := by
    unfold distW Wv ParallelQueryAlg.W
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hproj
  have h0 : 0 ≤ ‖A.finalState x - A.finalState y‖ := norm_nonneg _
  have hS0 : 0 ≤ ∑ r ∈ Finset.Icc 1 d, a r := Finset.sum_nonneg (fun r _ => norm_nonneg _)
  calc ‖A.finalState x - A.finalState y‖ ^ 2 ≤ (2 * ∑ r ∈ Finset.Icc 1 d, a r) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = 4 * (∑ r ∈ Finset.Icc 1 d, a r) ^ 2 := by ring
    _ ≤ 4 * (d * ∑ r ∈ Finset.Icc 1 d, a r ^ 2) := by rw [← hcard]; linarith
    _ ≤ 4 * d * distW (Wv A x) x y := by
        have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
        linarith

lemma sep (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) (hx : x ∈ A.RejSet)
    (hy : y ∈ A.AccSet) : 1 / 36 ≤ ‖A.finalState x - A.finalState y‖ ^ 2 := by
  have hB := (proposition_B_1 N t d A x y).2.2
  have hfx : A.acc x ≤ 1 / 3 := hx
  have hfy : 2 / 3 ≤ A.acc y := hy
  have hx0 := acc_nonneg A x
  have hy1 := acc_le_one A hd y
  set sx := Real.sqrt (A.acc x) with hsx
  set sy := Real.sqrt (A.acc y) with hsy
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg _
  have hsx2 : sx ^ 2 = A.acc x := Real.sq_sqrt hx0
  have hsy2 : sy ^ 2 = A.acc y := Real.sq_sqrt (by linarith)
  have hsx1 : sx ≤ 1 := by nlinarith
  have hsy1 : sy ≤ 1 := by nlinarith
  have hdiff : 1 / 6 ≤ sy - sx := by nlinarith
  have h2 : 0 ≤ (Real.sqrt (1 - A.acc x) - Real.sqrt (1 - A.acc y)) ^ 2 := sq_nonneg _
  nlinarith

end L62

namespace L45

open L62 C64

variable {N t d : ℕ}

lemma w_eq_proj (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) :
    A.w i r x = ‖projHit {i} (A.psi r x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  unfold ParallelQueryAlg.w projHit
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  simp only [PiLp.toLp_apply]
  by_cases h : i ∈ qset b
  · rw [if_pos h, if_pos ⟨i, by simp [h]⟩]
  · rw [if_neg h, if_neg (by
      rintro ⟨j, hj⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hj
      exact h (hj.2 ▸ hj.1))]
    simp

lemma projHit_sub {anc : ℕ} (B : Finset (Fin N)) (u v : QState N t anc) :
    projHit B u - projHit B v = projHit B (u - v) := by
  ext b
  simp only [projHit, PiLp.sub_apply, PiLp.toLp_apply]
  split_ifs <;> simp

lemma projHit_le {anc : ℕ} (B : Finset (Fin N)) (v : QState N t anc) : ‖projHit B v‖ ≤ ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro b _
  simp only [projHit, PiLp.toLp_apply]
  split_ifs <;> simp

lemma sqrt_w_lip (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x y : Cube N) :
    |Real.sqrt (A.w i r x) - Real.sqrt (A.w i r y)| ≤ ‖A.psi r x - A.psi r y‖ := by
  rw [w_eq_proj, w_eq_proj, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc |‖projHit {i} (A.psi r x)‖ - ‖projHit {i} (A.psi r y)‖|
      ≤ ‖projHit {i} (A.psi r x) - projHit {i} (A.psi r y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖projHit {i} (A.psi r x - A.psi r y)‖ := by rw [projHit_sub]
    _ ≤ ‖A.psi r x - A.psi r y‖ := projHit_le _ _

/-- the weight vector of the rounds before `r` -/
noncomputable def Wlt (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) : Fin N → ℝ :=
  fun j => ∑ r' ∈ Finset.Ico 1 r, A.w j r' x

lemma Wlt_nonneg (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N) (j : Fin N) : 0 ≤ Wlt A r x j :=
  Finset.sum_nonneg (fun r' _ => w_nonneg A j r' x)

lemma psi_diff_le (A : ParallelQueryAlg N t d) (r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d) (x y : Cube N) :
    ‖A.psi r x - A.psi r y‖ ^ 2 ≤ 4 * ((r : ℝ) - 1) * distW (Wlt A r x) x y := by
  have h1 := chain A x y r hr1 hrd
  set a : ℕ → ℝ := fun r' => ‖projHit (delta x y) (A.psi r' x)‖ with ha
  have hcs : (∑ r' ∈ Finset.Ico 1 r, a r') ^ 2 ≤ (Finset.Ico 1 r).card * ∑ r' ∈ Finset.Ico 1 r, a r' ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : ((Finset.Ico 1 r).card : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.card_Ico]; push_cast [Nat.cast_sub hr1]; ring
  have hproj : ∀ r' ∈ Finset.Ico 1 r, a r' ^ 2 ≤ ∑ i ∈ delta x y, A.w i r' x := by
    intro r' _
    exact projHit_sq (delta x y) (A.psi r' x)
  have hsum : ∑ r' ∈ Finset.Ico 1 r, a r' ^ 2 ≤ distW (Wlt A r x) x y := by
    unfold distW Wlt
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum hproj
  have h0 : 0 ≤ ‖A.psi r x - A.psi r y‖ := norm_nonneg _
  have hr1' : (0 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  calc ‖A.psi r x - A.psi r y‖ ^ 2 ≤ (2 * ∑ r' ∈ Finset.Ico 1 r, a r') ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = 4 * (∑ r' ∈ Finset.Ico 1 r, a r') ^ 2 := by ring
    _ ≤ 4 * (((r : ℝ) - 1) * ∑ r' ∈ Finset.Ico 1 r, a r' ^ 2) := by rw [← hcard]; linarith
    _ ≤ 4 * ((r : ℝ) - 1) * distW (Wlt A r x) x y := by
        have := mul_le_mul_of_nonneg_left hsum hr1'
        linarith

lemma prX_union {N : ℕ} (P Q R : Cube N → Prop) (h : ∀ x, P x → Q x ∨ R x) :
    prX P ≤ prX Q + prX R := by
  classical
  unfold prX
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter P ⊆ Finset.univ.filter Q ∪ Finset.univ.filter R := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

lemma prX_markov {N : ℕ} (f : Cube N → ℝ) (hf : ∀ x, 0 ≤ f x) (a : ℝ) (ha : 0 < a) :
    prX (fun x => a ≤ f x) * a ≤ EX f := by
  classical
  unfold prX EX
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ((Finset.univ.filter (fun x => a ≤ f x)).card : ℝ) * a
      = ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => a ≤ f x), f x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x, f x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => hf x)

lemma prX_compl {N : ℕ} (P : Cube N → Prop) : prX P + prX (fun x => ¬ P x) = 1 := by
  classical
  unfold prX
  rw [← add_div, div_eq_one_iff_eq (by positivity)]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cube N))) P
  have h2 : (Finset.univ : Finset (Cube N)).card = 2 ^ N := by simp
  rw [h2] at this
  have h3 : ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter (fun x => ¬ P x)).card : ℝ)
      = 2 ^ N := by exact_mod_cast this
  convert h3

end L45

namespace L62

lemma prX_mono' {N : ℕ} (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  classical
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx)

end L62


namespace C65

open L62 L45 C64

variable {N t d : ℕ}

lemma core (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d)
    (γr γ' : ℝ) (hγr : 0 < γr) (hγ' : 0 < γ') (ht : 1 ≤ t)
    (hE : EX (fun x => A.w i r x) ≤ γr) :
    prX (fun x => 4 * γr ≤ A.w i r x ∧ ∀ r' ∈ Finset.Ico 1 r, ∀ j, A.w j r' x ≤ γ') ≤
      2 * Real.exp (-(γr ^ 2 / (1024 * ((r : ℝ) - 1) ^ 4 * γ' * t))) := by
  have hf0 : ∀ x, 0 ≤ A.w i r x := fun x => w_nonneg A i r x
  have hr1 : 1 ≤ r := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have hr1R : (1 : ℝ) ≤ (r : ℝ) - 1 := by linarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  set S : Set (Cube N) := {x | A.w i r x ≤ 2 * γr} with hS
  have hSprob : 1 / 2 ≤ prSet S := by
    have h1 := prX_markov (fun x => A.w i r x) hf0 (2 * γr) (by positivity)
    have h2 : prX (fun x => 2 * γr ≤ A.w i r x) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h3 : prX (fun x => ¬ (x ∈ S)) ≤ prX (fun x => 2 * γr ≤ A.w i r x) := by
      apply prX_mono'
      intro x hx
      simp only [hS, Set.mem_setOf_eq, not_le] at hx
      exact hx.le
    have h4 := prX_compl (fun x => x ∈ S)
    unfold prSet
    linarith
  have hSne : S.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have : prSet S = 0 := by unfold prSet prX; rw [hcon]; simp
    linarith
  set ε : ℝ := γr / (16 * ((r : ℝ) - 1)) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hWt : ∀ x, ∑ j, Wlt A r x j ≤ (((r - 1) * t : ℕ) : ℝ) := by
    intro x
    unfold Wlt
    rw [Finset.sum_comm]
    calc ∑ r' ∈ Finset.Ico 1 r, ∑ j, A.w j r' x ≤ ∑ r' ∈ Finset.Ico 1 r, (t : ℝ) := by
          apply Finset.sum_le_sum
          intro r' hr'
          rw [Finset.mem_Ico] at hr'
          exact sum_w_le A x r' hr'.1 (by omega)
      _ = (((r - 1) * t : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast; ring
  have hT := talagrand_cor N S (Wlt A r) (fun x j => Wlt_nonneg A r x j) ((r - 1) * t) hWt
    (((r : ℝ) - 1) * γ') ε (by positivity) hεpos
  have hincl : prX (fun x => 4 * γr ≤ A.w i r x ∧ ∀ r' ∈ Finset.Ico 1 r, ∀ j, A.w j r' x ≤ γ') ≤
      prX (fun x => (∀ j, Wlt A r x j ≤ ((r : ℝ) - 1) * γ') ∧ ε ≤ distWSet (Wlt A r x) x S) := by
    apply prX_mono'
    rintro x ⟨hx, hgood⟩
    constructor
    · intro j
      unfold Wlt
      calc ∑ r' ∈ Finset.Ico 1 r, A.w j r' x ≤ ∑ r' ∈ Finset.Ico 1 r, γ' :=
            Finset.sum_le_sum (fun r' hr' => hgood r' hr' j)
        _ = ((r : ℝ) - 1) * γ' := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; push_cast [Nat.cast_sub hr1]; ring
    · unfold distWSet
      apply le_csInf (hSne.image _)
      rintro _ ⟨y, hy, rfl⟩
      have hyS : A.w i r y ≤ 2 * γr := hy
      have hlip := sqrt_w_lip A i r x y
      have hdiff := psi_diff_le A r hr1 hrd x y
      have hsx : 2 * Real.sqrt γr ≤ Real.sqrt (A.w i r x) := by
        rw [show 2 * Real.sqrt γr = Real.sqrt (4 * γr) by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt hx
      have hsy : Real.sqrt (A.w i r y) ≤ 3 / 2 * Real.sqrt γr := by
        have h1 : Real.sqrt (A.w i r y) ≤ Real.sqrt (2 * γr) := Real.sqrt_le_sqrt hyS
        have h2 : Real.sqrt (2 * γr) ≤ 3 / 2 * Real.sqrt γr := by
          rw [Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        linarith
      have hgap : Real.sqrt γr / 2 ≤ ‖A.psi r x - A.psi r y‖ := by
        rw [abs_le] at hlip; linarith [hlip.2]
      have hsq : γr / 4 ≤ ‖A.psi r x - A.psi r y‖ ^ 2 := by
        have h0 : 0 ≤ Real.sqrt γr / 2 := by positivity
        have := pow_le_pow_left₀ h0 hgap 2
        rw [div_pow, Real.sq_sqrt hγr.le] at this
        linarith
      rw [hε, div_le_iff₀ (by positivity)]
      nlinarith
  have hprS0 : 0 < prSet S := by linarith
  have hexpeq : -(1 / 4 * ε ^ 2 / (((r : ℝ) - 1) * γ' * (((r - 1) * t : ℕ) : ℝ))) =
      -(γr ^ 2 / (1024 * ((r : ℝ) - 1) ^ 4 * γ' * t)) := by
    rw [hε]; push_cast [Nat.cast_sub hr1]; field_simp; ring
  rw [hexpeq] at hT
  have h0 : 0 ≤ prX (fun x => (∀ j, Wlt A r x j ≤ ((r : ℝ) - 1) * γ') ∧
      ε ≤ distWSet (Wlt A r x) x S) := by unfold prX; positivity
  have : prX (fun x => (∀ j, Wlt A r x j ≤ ((r : ℝ) - 1) * γ') ∧ ε ≤ distWSet (Wlt A r x) x S) ≤
      2 * Real.exp (-(γr ^ 2 / (1024 * ((r : ℝ) - 1) ^ 4 * γ' * t))) := by nlinarith
  linarith

lemma prX_eq {N : ℕ} (P : Cube N → Prop) [DecidablePred P] :
    prX P = ((Finset.univ.filter P).card : ℝ) / 2 ^ N := by
  unfold prX
  congr

lemma prX_exists {N : ℕ} {ι : Type} [Fintype ι] (P : ι → Cube N → Prop) :
    prX (fun x => ∃ i, P i x) ≤ ∑ i, prX (P i) := by
  classical
  rw [prX_eq]
  simp only [prX_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter (fun x => ∃ i, P i x) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (P i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  exact_mod_cast h2

lemma w_le_one (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d)
    (x : Cube N) : A.w i r x ≤ 1 := by
  have hv := psi_norm A x r h1 h2
  have hsum : ∑ b, ‖(A.psi r x) b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv; exact hv
  unfold ParallelQueryAlg.w
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => sq_nonneg _)

end C65


open L62 L45 C64 C65 in
theorem C65.claim (N t d : ℕ) (ht : 1 ≤ t) (A : ParallelQueryAlg N t d) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d) (γr : ℝ)
    (hE : ∀ j : Fin N, EX (fun x => A.w j r x) ≤ γr) :
    prSet (A.BadLe r (4 * γr) ∩
        A.GoodLe (r - 1) (1 / 2048 * γr ^ 2 / ((r : ℝ) ^ 4 * t * (1 + Real.log (N / δ))))) ≤ δ := by
  set L := 1 + Real.log (N / δ) with hL
  set γ' := 1 / 2048 * γr ^ 2 / ((r : ℝ) ^ 4 * t * L) with hγ'
  have hr1 : 1 ≤ r := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  -- the empty case
  have hzero : (∀ x, x ∈ A.BadLe r (4 * γr) ∩ A.GoodLe (r - 1) γ' → False) →
      prSet (A.BadLe r (4 * γr) ∩ A.GoodLe (r - 1) γ') ≤ δ := by
    intro h
    unfold prSet
    rw [prX_eq_zero _ (fun x hx => h x hx)]
    exact hδ0.le
  rcases Nat.eq_zero_or_pos N with hN | hNpos
  · apply hzero
    rintro x ⟨hbad, -⟩
    apply hbad
    intro r' _ i
    exact absurd i.isLt (by omega)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hlog : 0 ≤ Real.log (N / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hEX0 : ∀ j : Fin N, 0 ≤ EX (fun x => A.w j r x) := fun j => by
    unfold EX; exact div_nonneg (Finset.sum_nonneg (fun x _ => w_nonneg A j r x)) (by positivity)
  -- γr ≤ 0
  by_cases hγr : γr ≤ 0
  · apply hzero
    rintro x ⟨hbad, hgood⟩
    have i0 : Fin N := ⟨0, hNpos⟩
    have hγ0 : γr = 0 := le_antisymm hγr ((hEX0 i0).trans (hE i0))
    apply hbad
    intro r' hr' i
    rw [Finset.mem_Icc] at hr'
    by_cases hrr : r' = r
    · subst hrr
      -- the weight vanishes because its mean is 0
      have hsum : ∑ y, A.w i r' y = 0 := by
        have h1 := hE i
        rw [hγ0] at h1
        have h2 := hEX0 i
        have h3 : EX (fun x => A.w i r' x) = 0 := le_antisymm h1 h2
        unfold EX at h3
        rcases div_eq_zero_iff.mp h3 with h | h
        · exact h
        · exfalso; have : (0 : ℝ) < 2 ^ N := by positivity
          linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => w_nonneg A i r' y)).mp hsum x
        (Finset.mem_univ _)
      rw [this, hγ0]; norm_num
    · have h1 := hgood r' (Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩) i
      have : γ' = 0 := by rw [hγ', hγ0]; simp
      rw [this] at h1; rw [hγ0]; linarith
  rw [not_le] at hγr
  -- 4 γr ≥ 1
  by_cases hγ4 : 1 ≤ 4 * γr
  · apply hzero
    rintro x ⟨hbad, -⟩
    apply hbad
    intro r' hr' i
    rw [Finset.mem_Icc] at hr'
    exact (w_le_one A i r' hr'.1 (by omega) x).trans hγ4
  rw [not_le] at hγ4
  have hden : 1 ≤ (r : ℝ) ^ 4 * t * L := by
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (r : ℝ) ^ 4 * t := by nlinarith
    nlinarith
  have hγ'pos : 0 < γ' := by rw [hγ']; positivity
  have hγ'le : γ' ≤ 4 * γr := by
    rw [hγ', div_le_iff₀ (by linarith)]
    nlinarith
  -- reduce to the round-r events
  have hsub : prSet (A.BadLe r (4 * γr) ∩ A.GoodLe (r - 1) γ') ≤
      prX (fun x => ∃ i, 4 * γr ≤ A.w i r x ∧ ∀ r' ∈ Finset.Ico 1 r, ∀ j, A.w j r' x ≤ γ') := by
    unfold prSet
    apply prX_mono'
    rintro x ⟨hbad, hgood⟩
    have hgood' : ∀ r' ∈ Finset.Ico 1 r, ∀ j, A.w j r' x ≤ γ' := by
      intro r' hr' j
      rw [Finset.mem_Ico] at hr'
      exact hgood r' (Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩) j
    by_contra hcon
    apply hbad
    intro r' hr' i
    rw [Finset.mem_Icc] at hr'
    by_cases hrr : r' = r
    · subst hrr
      by_contra h2
      rw [not_le] at h2
      exact hcon ⟨i, h2.le, hgood'⟩
    · exact (hgood' r' (Finset.mem_Ico.mpr ⟨hr'.1, by omega⟩) i).trans hγ'le
  refine hsub.trans ((prX_exists _).trans ?_)
  -- each index contributes at most δ / N
  have hterm : ∀ i : Fin N, prX (fun x => 4 * γr ≤ A.w i r x ∧
      ∀ r' ∈ Finset.Ico 1 r, ∀ j, A.w j r' x ≤ γ') ≤ δ / N := by
    intro i
    refine (core A i r hr2 hrd γr γ' hγr hγ'pos ht (hE i)).trans ?_
    set Y := γr ^ 2 / (1024 * ((r : ℝ) - 1) ^ 4 * γ' * t) with hY
    have hY2 : 2 * L ≤ Y := by
      have hr4 : ((r : ℝ) - 1) ^ 4 ≤ (r : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have hr14 : 0 < ((r : ℝ) - 1) ^ 4 := by
        have : (1 : ℝ) ≤ (r : ℝ) - 1 := by linarith
        positivity
      have hYeq : Y = 2 * (r : ℝ) ^ 4 * L / ((r : ℝ) - 1) ^ 4 := by
        rw [hY, hγ']
        field_simp
        ring
      rw [hYeq, le_div_iff₀ hr14]
      have hLpos : 0 < L := by linarith
      nlinarith
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have h1 : Real.exp (-Y) ≤ Real.exp (-(L + Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(L + Real.log 2)) = Real.exp (-1) * (δ / N) / 2 := by
      rw [hL, show -(1 + Real.log (N / δ) + Real.log 2) = -1 + (-Real.log (N / δ) - Real.log 2) by ring,
        Real.exp_add, Real.exp_sub, Real.exp_neg (Real.log (N / δ)), Real.exp_log (by positivity),
        Real.exp_log (by norm_num), inv_div]
      ring
    have h3 : Real.exp (-1) ≤ 1 := by
      rw [Real.exp_le_one_iff]; norm_num
    have h4 : 0 ≤ δ / N := by positivity
    calc 2 * Real.exp (-Y) ≤ 2 * (Real.exp (-1) * (δ / N) / 2) := by rw [← h2]; linarith
      _ = Real.exp (-1) * (δ / N) := by ring
      _ ≤ δ / N := by nlinarith
  calc ∑ i : Fin N, prX (fun x => 4 * γr ≤ A.w i r x ∧ ∀ r' ∈ Finset.Ico 1 r, ∀ j, A.w j r' x ≤ γ')
      ≤ ∑ i : Fin N, δ / N := Finset.sum_le_sum (fun i _ => hterm i)
    _ = δ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

namespace L63

open L62 L45 C64 C65

variable {N t d : ℕ}

lemma w1_le (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (η : ℝ) (hreg : A.IsRegular η) (i : Fin N)
    (x : Cube N) : A.w i 1 x ≤ η := by
  have hconst : ∀ y, A.w i 1 y = A.w i 1 x := by
    intro y
    have h := (proposition_B_1 N t d A y x).1
    have : A.psi 1 y = A.psi 1 x := by rw [← sub_eq_zero]; exact norm_eq_zero.mp h
    unfold ParallelQueryAlg.w; rw [this]
  have hle : ∀ y, A.w i 1 x ≤ A.W i y := by
    intro y
    rw [← hconst y]
    unfold ParallelQueryAlg.W
    exact Finset.single_le_sum (f := fun r => A.w i r y) (fun r _ => w_nonneg A i r y)
      (Finset.mem_Icc.mpr ⟨le_refl 1, hd⟩)
  have h1 : A.w i 1 x ≤ A.EW i := by
    unfold ParallelQueryAlg.EW EX
    rw [le_div_iff₀ (by positivity)]
    calc A.w i 1 x * 2 ^ N = ∑ y : Cube N, A.w i 1 x := by
          rw [Finset.sum_const, Finset.card_univ]; simp [mul_comm]
      _ ≤ ∑ y, A.W i y := Finset.sum_le_sum (fun y _ => hle y)
  exact h1.trans (hreg i)

lemma Ew_le (A : ParallelQueryAlg N t d) (η : ℝ) (hreg : A.IsRegular η) (i : Fin N) (r : ℕ)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) : EX (fun x => A.w i r x) ≤ η := by
  refine le_trans ?_ (hreg i)
  unfold ParallelQueryAlg.EW EX
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  unfold ParallelQueryAlg.W
  exact Finset.single_le_sum (f := fun r => A.w i r x) (fun r _ => w_nonneg A i r x)
    (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)

/-- the threshold sequence, indexed by `k = d - r` -/
noncomputable def seq (d t : ℕ) (L γd : ℝ) : ℕ → ℝ
  | 0 => γd
  | k + 1 => 1 / 2048 * seq d t L γd k ^ 2 / (4 * (((d - k : ℕ) : ℝ)) ^ 4 * t * L)

lemma seq_succ (d t : ℕ) (L γd : ℝ) (k : ℕ) :
    seq d t L γd (k + 1) = 1 / 2048 * seq d t L γd k ^ 2 / (4 * (((d - k : ℕ) : ℝ)) ^ 4 * t * L) := rfl

lemma seq_props (d t : ℕ) (L γd : ℝ) (ht : 1 ≤ t) (hL : 1 ≤ L) (hγ0 : 0 < γd) (hγ1 : γd ≤ 1 / 8) :
    ∀ k, k < d → 0 < seq d t L γd k ∧ seq d t L γd k ≤ 1 / 8 ∧
      (4 * 2048 * (d : ℝ) ^ 4 * t * L) * (γd / (4 * 2048 * (d : ℝ) ^ 4 * t * L)) ^ (2 ^ k) ≤
        seq d t L γd k
  | 0, hk => by
      refine ⟨hγ0, hγ1, ?_⟩
      simp only [pow_zero, pow_one]
      have hK : 0 < 4 * 2048 * (d : ℝ) ^ 4 * t * L := by
        have : (1 : ℝ) ≤ t := by exact_mod_cast ht
        have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
        positivity
      rw [mul_div_cancel₀ _ hK.ne']
      rfl
  | k + 1, hk => by
      obtain ⟨h0, h1, h2⟩ := seq_props d t L γd ht hL hγ0 hγ1 k (by omega)
      have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hdk : (1 : ℝ) ≤ ((d - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - k)
      have hdk' : ((d - k : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : d - k ≤ d)
      have hden : 1 ≤ 4 * (((d - k : ℕ) : ℝ)) ^ 4 * t * L := by
        have : (1 : ℝ) ≤ (((d - k : ℕ) : ℝ)) ^ 4 := one_le_pow₀ hdk
        have : (1 : ℝ) ≤ (((d - k : ℕ) : ℝ)) ^ 4 * t := by nlinarith
        nlinarith
      rw [seq_succ]
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_le_iff₀ (by linarith)]
        nlinarith
      · set K := 4 * 2048 * (d : ℝ) ^ 4 * t * L with hKdef
        set m := γd / K with hm
        have hK1 : (4 * 2048 : ℝ) * (((d - k : ℕ) : ℝ)) ^ 4 * t * L ≤ K := by
          rw [hKdef]
          have h4 : (((d - k : ℕ) : ℝ)) ^ 4 ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by linarith) hdk' 4
          have hpos : 0 ≤ (t : ℝ) * L := by positivity
          nlinarith
        have hKpos : 0 < K := by
          have : (0 : ℝ) < (4 * 2048 : ℝ) * (((d - k : ℕ) : ℝ)) ^ 4 * t * L := by positivity
          linarith
        have hm0 : 0 ≤ m := by rw [hm]; positivity
        have hpow : m ^ 2 ^ (k + 1) = (m ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hpow]
        have hsq : (K * m ^ 2 ^ k) ^ 2 ≤ seq d t L γd k ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        rw [le_div_iff₀ (by linarith)]
        have : K * (m ^ 2 ^ k) ^ 2 * (4 * (((d - k : ℕ) : ℝ)) ^ 4 * t * L) * 2048 ≤
            K * (m ^ 2 ^ k) ^ 2 * K := by
          have := mul_le_mul_of_nonneg_left hK1 (by positivity : 0 ≤ K * (m ^ 2 ^ k) ^ 2)
          nlinarith
        nlinarith

end L63

namespace L63

open L62 L45 C64 C65

variable {N t d : ℕ}

lemma first_bad (A : ParallelQueryAlg N t d) (γ : ℕ → ℝ) (x : Cube N)
    (h1 : x ∈ A.GoodLe 1 (4 * γ 1)) (hdd : x ∉ A.GoodLe d (4 * γ d)) :
    ∃ r ∈ Finset.Icc 2 d, x ∈ A.BadLe r (4 * γ r) ∩ A.GoodLe (r - 1) (4 * γ (r - 1)) := by
  classical
  have hex : ∃ r, x ∉ A.GoodLe r (4 * γ r) := ⟨d, hdd⟩
  set r0 := Nat.find hex with hr0
  have hspec : x ∉ A.GoodLe r0 (4 * γ r0) := Nat.find_spec hex
  have hle : r0 ≤ d := Nat.find_min' hex hdd
  have h0 : r0 ≠ 0 := by
    intro h
    apply hspec
    rw [h]
    intro r' hr' i
    simp at hr'
  have h1' : r0 ≠ 1 := by
    intro h
    apply hspec
    rw [h]; exact h1
  have hmin : x ∈ A.GoodLe (r0 - 1) (4 * γ (r0 - 1)) := by
    have := Nat.find_min hex (show r0 - 1 < r0 by omega)
    simpa using this
  exact ⟨r0, Finset.mem_Icc.mpr ⟨by omega, hle⟩, hspec, hmin⟩

lemma prX_exists_finset {N : ℕ} (S : Finset ℕ) (Q : ℕ → Cube N → Prop) :
    prX (fun x => ∃ r ∈ S, Q r x) ≤ ∑ r ∈ S, prX (Q r) := by
  classical
  rw [prX_eq]
  simp only [prX_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter (fun x => ∃ r ∈ S, Q r x) ⊆
      S.biUnion (fun r => Finset.univ.filter (Q r)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  exact_mod_cast h2

end L63

set_option maxHeartbeats 1000000 in
open L62 L45 C64 C65 L63 in
theorem L63.main : ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (δ : ℝ), 0 < δ → δ < 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ ((d : ℝ) * t * (1 + Real.log (N / δ))) ^ (-(C * 2 ^ d)) →
      prSet (A.BadStar (ParallelQueryAlg.gammaStar c d t δ)) ≤ δ := by
  intro c hc
  set X₀ : ℝ := min 2 (1 + c) with hX₀
  have hX₀1 : 1 < X₀ := lt_min (by norm_num) (by linarith)
  set q : ℝ := Real.log (65536 / c) / Real.log X₀ with hq
  set C : ℝ := (9 + max 0 q) / 2 + 1 with hC
  have hCpos : 0 < C := by rw [hC]; have := le_max_left 0 q; linarith
  refine ⟨C, hCpos, ?_⟩
  intro N t d ht hd A δ hδ0 hδ1 η hreg hη
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set ℓ := Real.log (1 / δ) with hℓ
  have hℓpos : 0 < ℓ := by rw [hℓ]; apply Real.log_pos; rw [lt_div_iff₀ hδ0]; linarith
  set γs := ParallelQueryAlg.gammaStar c d t δ with hγs
  have hγs_eq : γs = c / ((d : ℝ) ^ 4 * t * ℓ) := rfl
  have hγspos : 0 < γs := by rw [hγs_eq]; positivity
  have hzero : (∀ x, x ∈ A.BadStar γs → False) → prSet (A.BadStar γs) ≤ δ := by
    intro h
    unfold prSet
    rw [prX_eq_zero _ (fun x hx => h x hx)]
    exact hδ0.le
  rcases Nat.eq_zero_or_pos N with hN | hNpos
  · apply hzero
    rintro x ⟨r, -, i, -⟩
    exact absurd i.isLt (by omega)
  by_cases hγs1 : 1 < γs
  · apply hzero
    rintro x ⟨r, hr, i, hi⟩
    rw [Finset.mem_Icc] at hr
    have := w_le_one A i r hr.1 hr.2 x
    linarith
  rw [not_lt] at hγs1
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  set L₀ := 1 + Real.log (N / δ) with hL₀
  have hℓL₀ : ℓ ≤ Real.log (N / δ) := by
    rw [hℓ]; apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right hNR hδ0.le
  have hL₀1 : 1 ≤ L₀ := by rw [hL₀]; linarith
  set L := 1 + Real.log (N / (δ / d)) with hL
  have hLeq : L = 1 + Real.log d + Real.log (N / δ) := by
    rw [hL, show (N : ℝ) / (δ / d) = d * (N / δ) by field_simp]
    rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hlogd : Real.log d ≤ d - 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < d by linarith); linarith
  have hL1 : 1 ≤ L := by
    rw [hLeq]; have := Real.log_nonneg hdR; linarith
  have hLdL₀ : L ≤ d * L₀ := by
    rw [hLeq, hL₀]
    have : 0 ≤ ((d : ℝ) - 1) * Real.log (N / δ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- the thresholds
  set γd := γs / 8 with hγd
  have hγd0 : 0 < γd := by rw [hγd]; positivity
  have hγd1 : γd ≤ 1 / 8 := by rw [hγd]; linarith
  set γ : ℕ → ℝ := fun r => seq d t L γd (d - r) with hγ
  have hprops : ∀ r, 1 ≤ r → r ≤ d → 0 < γ r ∧ γ r ≤ 1 / 8 ∧
      (4 * 2048 * (d : ℝ) ^ 4 * t * L) * (γd / (4 * 2048 * (d : ℝ) ^ 4 * t * L)) ^ (2 ^ (d - r)) ≤
        γ r := fun r h1 h2 => seq_props d t L γd ht hL1 hγd0 hγd1 (d - r) (by omega)
  -- the key numeric fact: η ≤ γ r
  set X := (d : ℝ) * t * L₀ with hX
  have hX1 : 1 ≤ X := by
    rw [hX]; have : (1 : ℝ) ≤ d * t := by nlinarith
    nlinarith
  have hXX₀ : X₀ ≤ X := by
    by_cases hdt : 2 ≤ d * t
    · have h2 : (2 : ℝ) ≤ d * t := by exact_mod_cast hdt
      have : (2 : ℝ) ≤ X := by rw [hX]; nlinarith
      exact (min_le_left _ _).trans this
    · have hd1 : d = 1 := by
        rcases Nat.lt_or_ge d 2 with h | h
        · omega
        · exfalso; apply hdt; nlinarith
      have ht1 : t = 1 := by
        rcases Nat.lt_or_ge t 2 with h | h
        · omega
        · exfalso; apply hdt; rw [hd1]; omega
      have hγs' : γs = c / ℓ := by rw [hγs_eq, hd1, ht1]; simp
      have hℓc : c ≤ ℓ := by
        rw [hγs'] at hγs1
        rwa [div_le_one hℓpos] at hγs1
      have : 1 + c ≤ X := by
        rw [hX, hd1, ht1, hL₀]; push_cast; linarith
      exact (min_le_right _ _).trans this
  have hXpos : 0 < X := by linarith
  have hpowX : 65536 / c ≤ X ^ (2 * C - 9) := by
    have h1 : X₀ ^ q = 65536 / c := by
      rw [hq, Real.rpow_def_of_pos (by linarith)]
      rw [show Real.log X₀ * (Real.log (65536 / c) / Real.log X₀) = Real.log (65536 / c) by
        field_simp [(Real.log_pos hX₀1).ne']]
      exact Real.exp_log (by positivity)
    have h2 : q ≤ 2 * C - 9 := by
      rw [hC]; have := le_max_right 0 q; linarith
    calc 65536 / c = X₀ ^ q := h1.symm
      _ ≤ X₀ ^ (2 * C - 9) := Real.rpow_le_rpow_of_exponent_le hX₀1.le h2
      _ ≤ X ^ (2 * C - 9) := Real.rpow_le_rpow (by linarith) hXX₀ (by
          rw [hC]; have := le_max_left 0 q; linarith)
  set K := 4 * 2048 * (d : ℝ) ^ 4 * t * L with hK
  set m := γd / K with hm
  have hK1 : 1 ≤ K := by
    rw [hK]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 4 := one_le_pow₀ hdR
    have : (1 : ℝ) ≤ (d : ℝ) ^ 4 * t := by nlinarith
    nlinarith
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm1 : m ≤ 1 := by
    rw [hm, div_le_one (by linarith)]; linarith
  have hmX : c / 65536 * X ^ (-(9 : ℝ)) ≤ m := by
    have hm_eq : m = c / (65536 * ((d : ℝ) ^ 8 * t ^ 2 * ℓ * L)) := by
      rw [hm, hK, hγd, hγs_eq]; field_simp; ring
    rw [hm_eq, Real.rpow_neg hXpos.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    -- d^8 t^2 ℓ L ≤ X^9
    have hℓ1 : ℓ ≤ L₀ := by rw [hL₀]; linarith
    have h1 : (d : ℝ) ^ 8 * t ^ 2 * ℓ * L ≤ (d : ℝ) ^ 9 * t ^ 2 * L₀ ^ 2 := by
      have hpos : 0 ≤ (d : ℝ) ^ 8 * t ^ 2 := by positivity
      calc (d : ℝ) ^ 8 * t ^ 2 * ℓ * L ≤ (d : ℝ) ^ 8 * t ^ 2 * L₀ * (d * L₀) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hℓ1 hpos) hLdL₀ (by linarith) (by positivity)
        _ = (d : ℝ) ^ 9 * t ^ 2 * L₀ ^ 2 := by ring
    have h2 : (d : ℝ) ^ 9 * t ^ 2 * L₀ ^ 2 ≤ X ^ 9 := by
      rw [hX, mul_pow, mul_pow]
      have ht9 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 9 := pow_le_pow_right₀ htR (by norm_num)
      have hL9 : L₀ ^ 2 ≤ L₀ ^ 9 := pow_le_pow_right₀ hL₀1 (by norm_num)
      have hd9 : (0 : ℝ) ≤ (d : ℝ) ^ 9 := by positivity
      apply mul_le_mul (mul_le_mul_of_nonneg_left ht9 hd9) hL9 (by positivity) (by positivity)
    have hX9 : (d : ℝ) ^ 8 * t ^ 2 * ℓ * L ≤ X ^ 9 := h1.trans h2
    have hpos : 0 < (d : ℝ) ^ 8 * t ^ 2 * ℓ * L := by positivity
    rw [show c / 65536 * (X ^ 9)⁻¹ = c / (65536 * X ^ 9) by field_simp]
    apply div_le_div_of_nonneg_left hc.le (by positivity)
    linarith
  have hηγ : ∀ r, 1 ≤ r → r ≤ d → η ≤ γ r := by
    intro r h1 h2
    obtain ⟨-, -, hlow⟩ := hprops r h1 h2
    have hstep1 : X ^ (-(C * 2 ^ d)) = (X ^ (-(2 * C))) ^ (2 ^ (d - 1)) := by
      rw [← Real.rpow_natCast (X ^ (-(2 * C))) (2 ^ (d - 1)), ← Real.rpow_mul hXpos.le]
      congr 1
      push_cast
      have : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    have hstep2 : X ^ (-(2 * C)) ≤ c / 65536 * X ^ (-(9 : ℝ)) := by
      have : X ^ (-(2 * C)) = X ^ (-(9 : ℝ)) * (X ^ (2 * C - 9))⁻¹ := by
        rw [← Real.rpow_neg hXpos.le, ← Real.rpow_add hXpos]; congr 1; ring
      rw [this, mul_comm (c / 65536)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      exact hpowX
    have hstep3 : (X ^ (-(2 * C))) ^ (2 ^ (d - 1)) ≤ m ^ (2 ^ (d - 1)) :=
      pow_le_pow_left₀ (by positivity) (hstep2.trans hmX) _
    have hstep4 : m ^ (2 ^ (d - 1)) ≤ m ^ (2 ^ (d - r)) :=
      pow_le_pow_of_le_one hm0.le hm1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hstep5 : m ^ (2 ^ (d - r)) ≤ K * m ^ (2 ^ (d - r)) := by
      have : 0 ≤ m ^ (2 ^ (d - r)) := by positivity
      nlinarith
    calc η ≤ X ^ (-(C * 2 ^ d)) := hη
      _ = (X ^ (-(2 * C))) ^ (2 ^ (d - 1)) := hstep1
      _ ≤ m ^ (2 ^ (d - 1)) := hstep3
      _ ≤ m ^ (2 ^ (d - r)) := hstep4
      _ ≤ K * m ^ (2 ^ (d - r)) := hstep5
      _ ≤ γ r := hlow
  -- the thresholds match those of Claim 6.5
  have hmatch : ∀ r, 2 ≤ r → r ≤ d →
      4 * γ (r - 1) = 1 / 2048 * γ r ^ 2 / ((r : ℝ) ^ 4 * t * (1 + Real.log (N / (δ / d)))) := by
    intro r h2 hrd
    simp only [hγ]
    rw [show d - (r - 1) = (d - r) + 1 by omega, seq_succ, show d - (d - r) = r by omega]
    rw [← hL]
    field_simp
  -- decomposition of the bad event
  have hsub : prSet (A.BadStar γs) ≤ prX (fun x => ∃ r ∈ Finset.Icc 2 d,
      x ∈ A.BadLe r (4 * γ r) ∩ A.GoodLe (r - 1) (4 * γ (r - 1))) := by
    unfold prSet
    apply prX_mono'
    intro x hx
    apply first_bad A γ x
    · intro r' hr' i
      rw [Finset.mem_Icc] at hr'
      have hr'1 : r' = 1 := by omega
      subst hr'1
      have := w1_le A hd η hreg i x
      have := hηγ 1 le_rfl hd
      have := (hprops 1 le_rfl hd).1
      linarith
    · intro hgood
      obtain ⟨r, hr, i, hi⟩ := hx
      have h1 := hgood r hr i
      have h2 : 4 * γ d = γs / 2 := by
        simp only [hγ, Nat.sub_self]; rw [show seq d t L γd 0 = γd from rfl, hγd]; ring
      rw [h2] at h1
      linarith
  refine hsub.trans ((prX_exists_finset _ _).trans ?_)
  have hδd : 0 < δ / d := by positivity
  have hδd1 : δ / d ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  calc ∑ r ∈ Finset.Icc 2 d, prX (fun x => x ∈ A.BadLe r (4 * γ r) ∩ A.GoodLe (r - 1) (4 * γ (r - 1)))
      ≤ ∑ r ∈ Finset.Icc 2 d, δ / d := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hE : ∀ j : Fin N, EX (fun x => A.w j r x) ≤ γ r := fun j =>
          (Ew_le A η hreg j r (by omega) hr.2).trans (hηγ r (by omega) hr.2)
        have := C65.claim N t d ht A (δ / d) hδd hδd1 r hr.1 hr.2 (γ r) hE
        rw [← hmatch r hr.1 hr.2] at this
        exact this
    _ ≤ δ := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        rw [show ((d + 1 - 2 : ℕ) : ℝ) = (d : ℝ) - 1 by
          rw [Nat.cast_sub (by omega)]; push_cast; ring]
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        rw [show ((d : ℝ) - 1) * δ = δ * d - δ by ring]
        linarith

open L62 C64 in
theorem L62.main (N t d : ℕ) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (A : ParallelQueryAlg N t d) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
      prSet A.AccSet * prSet (A.RejSet ∩ A.GoodStar (ParallelQueryAlg.gammaStar (1 / (4 * 144 ^ 2)) d t δ)) ≤ δ := by
  set c : ℝ := 1 / (4 * 144 ^ 2) with hc
  set L := Real.log (1 / δ) with hL
  have hLpos : 0 < L := by
    rw [hL]; apply Real.log_pos; rw [lt_div_iff₀ hδ0]; linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set γs := ParallelQueryAlg.gammaStar c d t δ with hγs
  have hγpos : 0 < γs := by
    rw [hγs]; unfold ParallelQueryAlg.gammaStar
    apply div_pos (by rw [hc]; norm_num); positivity
  have hprA0 : 0 ≤ prSet A.AccSet := by unfold prSet prX; positivity
  -- empty accepting set
  by_cases hAcc : A.AccSet = ∅
  · have : prSet A.AccSet = 0 := by unfold prSet prX; rw [hAcc]; simp
    rw [this, zero_mul]; exact hδ0.le
  have hAne : A.AccSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hAcc
  -- apply the Talagrand corollary to the total weights
  set ε : ℝ := 1 / (144 * d) with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hW0 : ∀ x i, 0 ≤ Wv A x i := fun x i => by
    unfold Wv ParallelQueryAlg.W
    exact Finset.sum_nonneg (fun r _ => w_nonneg A i r x)
  have hWt : ∀ x, ∑ i, Wv A x i ≤ ((d * t : ℕ) : ℝ) := by
    intro x
    unfold Wv ParallelQueryAlg.W
    rw [Finset.sum_comm]
    calc ∑ r ∈ Finset.Icc 1 d, ∑ i, A.w i r x ≤ ∑ r ∈ Finset.Icc 1 d, (t : ℝ) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [Finset.mem_Icc] at hr
          exact sum_w_le A x r hr.1 hr.2
      _ = ((d * t : ℕ) : ℝ) := by simp
  have hT := talagrand_cor N A.AccSet (Wv A) hW0 (d * t) hWt (d * γs) ε (by positivity) hεpos
  -- inclusion of events
  have hincl : prSet (A.RejSet ∩ A.GoodStar γs) ≤
      prX (fun x => (∀ i, Wv A x i ≤ d * γs) ∧ ε ≤ distWSet (Wv A x) x A.AccSet) := by
    unfold prSet
    apply prX_mono'
    rintro x ⟨hxR, hxG⟩
    constructor
    · intro i
      unfold Wv ParallelQueryAlg.W
      have hgood : ∀ r ∈ Finset.Icc 1 d, A.w i r x ≤ γs := by
        intro r hr
        by_contra hcon
        apply hxG
        exact ⟨r, hr, i, le_of_lt (not_le.mp hcon)⟩
      calc ∑ r ∈ Finset.Icc 1 d, A.w i r x ≤ ∑ r ∈ Finset.Icc 1 d, γs := Finset.sum_le_sum hgood
        _ = d * γs := by simp
    · unfold distWSet
      apply le_csInf (hAne.image _)
      rintro _ ⟨y, hy, rfl⟩
      have h1 := sep A hd x y hxR hy
      have h2 := dist_lower A hd x y
      rw [hε, div_le_iff₀ (by positivity)]
      nlinarith
  -- the exponent equals log(1/δ)
  have hexp : -(1 / 4 * ε ^ 2 / (d * γs * ((d * t : ℕ) : ℝ))) = -L := by
    rw [hε, hγs]
    unfold ParallelQueryAlg.gammaStar
    rw [hc]
    push_cast
    field_simp
    ring
  rw [hexp, hL, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv] at hT
  calc prSet A.AccSet * prSet (A.RejSet ∩ A.GoodStar γs)
      ≤ prSet A.AccSet * prX (fun x => (∀ i, Wv A x i ≤ d * γs) ∧ ε ≤ distWSet (Wv A x) x A.AccSet) :=
        mul_le_mul_of_nonneg_left hincl hprA0
    _ ≤ δ := hT

namespace L61

lemma prX_pos {N : ℕ} (P : Cube N → Prop) (h : 0 < prX P) : ∃ x, P x := by
  by_contra hc
  rw [not_exists] at hc
  have := C64.prX_eq_zero P hc
  linarith

lemma rpow_neg_le_of_le {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 ≤ s) :
    b ^ (-s) ≤ a ^ (-s) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg ha.le]
  apply inv_anti₀ (Real.rpow_pos_of_pos ha _)
  exact Real.rpow_le_rpow ha.le hab hs

end L61

set_option maxHeartbeats 1000000 in
open L62 L45 C64 C65 L63 L61 in
theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ ((d : ℝ) * t * (1 + Real.log (N / δ))) ^ (-(C * 2 ^ d)) → A.deltaAR ≤ δ := by
  obtain ⟨C', hC'pos, hC'⟩ := L63.main (1 / (4 * 144 ^ 2)) (by norm_num)
  set X₀ : ℝ := 1 + Real.log 2 with hX₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX₀1 : 1 < X₀ := by rw [hX₀]; linarith
  have hlogX₀ : 0 < Real.log X₀ := Real.log_pos hX₀1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set C : ℝ := C' + C' * Real.log 3 / Real.log X₀ + 1 with hC
  have hCpos : 0 < C := by rw [hC]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro N t d ht hd A δ hδ0 hδ1 η hreg hη
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- deltaAR ≤ 1/2 since Acc and Rej are disjoint
  have hsum : prSet A.AccSet + prSet A.RejSet ≤ 1 := by
    have h1 : prSet A.AccSet ≤ prX (fun x => ¬ (x ∈ A.RejSet)) := by
      unfold prSet
      apply prX_mono'
      intro x hx hxR
      have h1 : (2 / 3 : ℝ) ≤ A.acc x := hx
      have h2 : A.acc x ≤ (1 / 3 : ℝ) := hxR
      linarith
    have h2 := prX_compl (fun x => x ∈ A.RejSet)
    unfold prSet at h1 ⊢
    linarith
  have hhalf : A.deltaAR ≤ 1 / 2 := by
    unfold ParallelQueryAlg.deltaAR
    have := min_le_left (prSet A.AccSet) (prSet A.RejSet)
    have := min_le_right (prSet A.AccSet) (prSet A.RejSet)
    linarith
  by_cases hδ2 : 1 / 2 ≤ δ
  · linarith
  rw [not_le] at hδ2
  by_contra hcon
  rw [not_le] at hcon
  have hpA : δ < prSet A.AccSet := lt_of_lt_of_le hcon (min_le_left _ _)
  have hpR : δ < prSet A.RejSet := lt_of_lt_of_le hcon (min_le_right _ _)
  -- N ≥ 1
  obtain ⟨x0, hx0⟩ := prX_pos _ (lt_trans hδ0 hpA)
  obtain ⟨y0, hy0⟩ := prX_pos _ (lt_trans hδ0 hpR)
  have hNpos : 1 ≤ N := by
    by_contra hN
    have hN0 : N = 0 := by omega
    subst hN0
    have : x0 = y0 := funext (fun i => i.elim0)
    have h1 : (2 / 3 : ℝ) ≤ A.acc x0 := hx0
    have h2 : A.acc y0 ≤ (1 / 3 : ℝ) := hy0
    rw [this] at h1; linarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  -- the smaller failure probability
  set δ' := δ ^ 2 / 4 with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' < 1 := by rw [hδ']; nlinarith
  set X := (d : ℝ) * t * (1 + Real.log (N / δ)) with hX
  set X' := (d : ℝ) * t * (1 + Real.log (N / δ')) with hX'
  have hlogNδ : Real.log 2 ≤ Real.log (N / δ) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ0]; nlinarith
  have hXX₀ : X₀ ≤ X := by
    rw [hX, hX₀]
    have : (1 : ℝ) ≤ d * t := by nlinarith
    have : 0 ≤ 1 + Real.log (N / δ) := by linarith
    nlinarith
  have hXpos : 0 < X := by linarith
  have hX'3 : X' ≤ 3 * X := by
    have hlog' : Real.log (N / δ') ≤ 2 + 2 * Real.log (N / δ) := by
      have heq : (N : ℝ) / δ' = 4 * N * (1 / δ) ^ 2 := by rw [hδ']; field_simp
      rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      have h4 : Real.log 4 < 2 := by
        have := Real.log_two_lt_d9
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
      have hN0 : 0 ≤ Real.log N := Real.log_nonneg hNR
      have hsplit : Real.log (N / δ) = Real.log N + Real.log (1 / δ) := by
        rw [div_eq_mul_one_div (N : ℝ) δ, Real.log_mul (by positivity) (by positivity)]
      push_cast
      rw [hsplit]
      linarith
    rw [hX', hX]
    have hdt : (0 : ℝ) ≤ d * t := by positivity
    have h1 : 1 + Real.log (N / δ') ≤ 3 * (1 + Real.log (N / δ)) := by linarith
    nlinarith
  have hX'pos : 0 < X' := by
    rw [hX']
    have : 0 ≤ Real.log (N / δ') := Real.log_nonneg (by rw [le_div_iff₀ hδ'0]; linarith)
    positivity
  -- comparison of the regularity thresholds
  set s : ℝ := 2 ^ d with hs
  have hs0 : 0 ≤ s := by positivity
  have hkey : X ^ (-(C * s)) ≤ X' ^ (-(C' * s)) := by
    have h3 : (3 : ℝ) ^ C' ≤ X ^ (C - C') := by
      have h1 : (3 : ℝ) ^ C' = X₀ ^ (C' * Real.log 3 / Real.log X₀) := by
        rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by linarith)]
        congr 1
        field_simp
      rw [h1]
      calc X₀ ^ (C' * Real.log 3 / Real.log X₀) ≤ X₀ ^ (C - C') :=
            Real.rpow_le_rpow_of_exponent_le hX₀1.le (by rw [hC]; linarith)
        _ ≤ X ^ (C - C') := Real.rpow_le_rpow (by linarith) hXX₀ (by
            rw [hC]; have : 0 ≤ C' * Real.log 3 / Real.log X₀ := by positivity
            linarith)
    have hsplit : X ^ (-(C * s)) = X ^ (-(C' * s)) * (X ^ (C - C')) ^ (-s) := by
      rw [← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos]
      congr 1; ring
    have h4 : (X ^ (C - C')) ^ (-s) ≤ ((3 : ℝ) ^ C') ^ (-s) :=
      rpow_neg_le_of_le (by positivity) h3 hs0
    have h5 : X ^ (-(C' * s)) * ((3 : ℝ) ^ C') ^ (-s) = (3 * X) ^ (-(C' * s)) := by
      rw [← Real.rpow_mul (by norm_num), Real.mul_rpow (by norm_num) hXpos.le]
      rw [mul_comm]
      congr 2; ring
    have h6 : (3 * X) ^ (-(C' * s)) ≤ X' ^ (-(C' * s)) :=
      rpow_neg_le_of_le hX'pos hX'3 (by positivity)
    calc X ^ (-(C * s)) = X ^ (-(C' * s)) * (X ^ (C - C')) ^ (-s) := hsplit
      _ ≤ X ^ (-(C' * s)) * ((3 : ℝ) ^ C') ^ (-s) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (3 * X) ^ (-(C' * s)) := h5
      _ ≤ X' ^ (-(C' * s)) := h6
  have hη' : η ≤ X' ^ (-(C' * 2 ^ d)) := le_trans hη hkey
  -- the two lemmas
  have hbad := hC' N t d ht hd A δ' hδ'0 hδ'1 η hreg hη'
  have hgood := L62.main N t d ht hd A δ' hδ'0 hδ'1
  set G := A.GoodStar (ParallelQueryAlg.gammaStar (1 / (4 * 144 ^ 2)) d t δ') with hG
  have hRG : prSet A.RejSet ≤ prSet (A.RejSet ∩ G) +
      prSet (A.BadStar (ParallelQueryAlg.gammaStar (1 / (4 * 144 ^ 2)) d t δ')) := by
    unfold prSet
    apply prX_union
    intro x hx
    by_cases hxG : x ∈ G
    · left; exact ⟨hx, hxG⟩
    · right
      rw [hG] at hxG
      unfold ParallelQueryAlg.GoodStar at hxG
      simpa using hxG
  have hRG' : prSet A.RejSet - δ' ≤ prSet (A.RejSet ∩ G) := by linarith
  have hpos : 0 ≤ prSet A.RejSet - δ' := by
    have : δ' ≤ δ := by rw [hδ']; nlinarith
    linarith
  have h1 : δ * (prSet A.RejSet - δ') ≤ prSet A.AccSet * prSet (A.RejSet ∩ G) :=
    mul_le_mul hpA.le hRG' hpos (by linarith)
  have h2 : δ * (δ - δ') ≤ δ * (prSet A.RejSet - δ') :=
    mul_le_mul_of_nonneg_left (by linarith) hδ0.le
  have h3 : δ' < δ * (δ - δ') := by
    rw [hδ']; nlinarith
  linarith
