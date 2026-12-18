-- Prove2me | solution 1 for QSpeedupDepth.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:20:04.128097+00:00
-- url     : https://prove2.me/submissions/2c1de2a9-67ee-4eab-ba3a-a0cf349f0239

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Theorems.hex_47.hex_3e.Thm_TalagrandConc1995_thm4_1_1_convex_hull_faithful
import Theorems.hex_50.hex_8c.Thm_QSpeedupDepth_proposition_B_1
import Theorems.hex_00.hex_8d.Thm_QSpeedupDepth_claim_7_6
import Theorems.hex_cd.hex_1b.Thm_QSpeedupDepth_proposition_7_7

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

namespace L62

lemma prX_mono' {N : ℕ} (P Q : Cube N → Prop) (h : ∀ x, P x → Q x) : prX P ≤ prX Q := by
  classical
  unfold prX
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h x hx)

end L62


namespace L72

open C64

variable {N : ℕ}

/-- marginal probability `Pr_{S ∼ D}[i ∈ S]` -/
noncomputable def pm (D : SetDist N) (i : Fin N) : ℝ := prS D (fun S => i ∈ S)

lemma prS_eq (D : SetDist N) (P : Finset (Fin N) → Prop) [DecidablePred P] :
    prS D P = ∑ S, if P S then D S else 0 := by
  unfold prS; rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  congr

lemma prS_nonneg (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P : Finset (Fin N) → Prop) : 0 ≤ prS D P := by
  classical
  rw [prS_eq]; exact Finset.sum_nonneg (fun S _ => by split_ifs <;> simp [hD S])

lemma prS_mono (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop)
    (h : ∀ S, P S → Q S) : prS D P ≤ prS D Q := by
  classical
  rw [prS_eq, prS_eq]
  apply Finset.sum_le_sum
  intro S _
  by_cases hP : P S
  · rw [if_pos hP, if_pos (h S hP)]
  · rw [if_neg hP]; split_ifs <;> simp [hD S]

lemma prS_or (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop) :
    prS D (fun S => P S ∨ Q S) ≤ prS D P + prS D Q := by
  classical
  rw [prS_eq, prS_eq, prS_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro S _
  by_cases hP : P S <;> by_cases hQ : Q S <;> simp [hP, hQ, hD S]

lemma prS_union_bound (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (B : Finset (Fin N)) :
    prS D (fun S => (S ∩ B).Nonempty) ≤ ∑ i ∈ B, pm D i := by
  classical
  unfold pm
  simp only [prS_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro S _
  by_cases h : (S ∩ B).Nonempty
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    rw [Finset.mem_inter] at hi
    have := Finset.single_le_sum (f := fun i => if i ∈ S then D S else 0)
      (fun i _ => by split_ifs <;> simp [hD S]) hi.2
    simpa [hi.1] using this
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hD S])

lemma sum_pm_le (D : SetDist N) (hD : IsSetDist D) (t : ℕ) (hsupp : SupportedLE D t) :
    ∑ i, pm D i ≤ t := by
  classical
  unfold pm
  simp only [prS_eq]
  rw [Finset.sum_comm]
  calc ∑ S, ∑ i : Fin N, (if i ∈ S then D S else 0) = ∑ S, (S.card : ℝ) * D S := by
        apply Finset.sum_congr rfl
        intro S _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 2
        simp
    _ ≤ ∑ S, (t : ℝ) * D S := by
        apply Finset.sum_le_sum
        intro S _
        by_cases hS : t < S.card
        · rw [hsupp S hS]; simp
        · rw [not_lt] at hS
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (hD.1 S)
    _ = t := by rw [← Finset.mul_sum, hD.2, mul_one]

lemma chunk (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (γ : ℝ)
    (hsp : IsSpread D m γ) :
    ∀ k : ℕ, ∀ B : Finset (Fin N), B.card ≤ k →
      prS D (fun S => (S ∩ B).Nonempty) ≤ γ + γ * B.card / m := by
  have hγ_of : ∀ T : Finset (Fin N), T.card = m → prS D (fun S => (S ∩ T).Nonempty) < γ := by
    intro T hT
    by_contra h
    exact hsp ⟨T, hT, not_lt.mp h⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  intro k
  induction k with
  | zero =>
    intro B hB
    have : B = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    have : prS D (fun S => (S ∩ ∅).Nonempty) = 0 := by
      classical
      rw [prS_eq]; simp
    rw [this]
    have hγ0 : 0 ≤ γ := by
      obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
        (by simpa using hmN)
      have := hγ_of T hT
      have := prS_nonneg D hD (fun S => (S ∩ T).Nonempty)
      linarith
    simp; linarith
  | succ k ih =>
    intro B hB
    by_cases hBm : B.card ≤ m
    · obtain ⟨T, hBT, hT⟩ := Finset.exists_superset_card_eq hBm (by simpa using hmN)
      have h1 : prS D (fun S => (S ∩ B).Nonempty) ≤ prS D (fun S => (S ∩ T).Nonempty) := by
        apply prS_mono D hD
        intro S hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.mem_inter] at hi
        exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, hBT hi.2⟩⟩
      have h2 := hγ_of T hT
      have h3 : 0 ≤ γ * B.card / m := by
        have := prS_nonneg D hD (fun S => (S ∩ T).Nonempty)
        have hγ0 : 0 ≤ γ := by linarith
        positivity
      linarith
    · rw [not_le] at hBm
      obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq (show m ≤ B.card by omega)
      have hsplit : prS D (fun S => (S ∩ B).Nonempty) ≤
          prS D (fun S => (S ∩ C).Nonempty) + prS D (fun S => (S ∩ (B \ C)).Nonempty) := by
        refine le_trans (prS_mono D hD _ (fun S => (S ∩ C).Nonempty ∨ (S ∩ (B \ C)).Nonempty) ?_)
          (prS_or D hD _ _)
        intro S hS
        obtain ⟨i, hi⟩ := hS
        rw [Finset.mem_inter] at hi
        by_cases hiC : i ∈ C
        · left; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, hiC⟩⟩
        · right; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_sdiff.mpr ⟨hi.2, hiC⟩⟩⟩
      have hcard : (B \ C).card = B.card - m := by rw [Finset.card_sdiff_of_subset hCB, hC]
      have hih := ih (B \ C) (by omega)
      have hC1 : prS D (fun S => (S ∩ C).Nonempty) ≤ γ := (hγ_of C hC).le
      rw [hcard, Nat.cast_sub (by omega)] at hih
      have : γ + γ * ((B.card : ℝ) - m) / m = γ * B.card / m := by
        field_simp; ring
      linarith

lemma distD_le (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (m : ℕ) (hm1 : 1 ≤ m) (hmN : m ≤ N) (γ : ℝ)
    (hγ : 0 < γ) (hsp : IsSpread D m γ) (x y : Cube N) :
    distD D x y ≤ γ + distW (fun i => min (pm D i) (γ / m)) x y := by
  classical
  unfold distD distW
  set Δ := delta x y
  set H := Δ.filter (fun i => γ / m < pm D i) with hH
  set L := Δ.filter (fun i => ¬ (γ / m < pm D i)) with hLdef
  have h1 : prS D (fun S => (S ∩ Δ).Nonempty) ≤
      prS D (fun S => (S ∩ H).Nonempty) + prS D (fun S => (S ∩ L).Nonempty) := by
    refine le_trans (prS_mono D hD _ (fun S => (S ∩ H).Nonempty ∨ (S ∩ L).Nonempty) ?_)
      (prS_or D hD _ _)
    intro S hS
    obtain ⟨i, hi⟩ := hS
    rw [Finset.mem_inter] at hi
    by_cases hiH : γ / m < pm D i
    · left; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2, hiH⟩⟩⟩
    · right; exact ⟨i, Finset.mem_inter.mpr ⟨hi.1, Finset.mem_filter.mpr ⟨hi.2, hiH⟩⟩⟩
  have h2 := chunk D hD m hm1 hmN γ hsp H.card H le_rfl
  have h3 := prS_union_bound D hD L
  have hsum : ∑ i ∈ Δ, min (pm D i) (γ / m) =
      ∑ i ∈ H, min (pm D i) (γ / m) + ∑ i ∈ L, min (pm D i) (γ / m) :=
    (Finset.sum_filter_add_sum_filter_not Δ _ _).symm
  have hHsum : ∑ i ∈ H, min (pm D i) (γ / m) = γ * H.card / m := by
    rw [Finset.sum_congr rfl (fun i hi => min_eq_right (Finset.mem_filter.mp hi).2.le)]
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hLsum : ∑ i ∈ L, min (pm D i) (γ / m) = ∑ i ∈ L, pm D i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact min_eq_left (not_lt.mp (Finset.mem_filter.mp hi).2)
  rw [hsum, hHsum, hLsum]
  linarith

end L72

open C64 L62 L72 in
theorem L72.main : ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
    (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
    ∀ γ τ : ℝ, 0 < γ → γ < τ →
      prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
        Real.exp (-(c * (τ - γ) ^ 2 * m / (γ * t))) := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro N t A D hD m hm1 hmN γ τ hγ hγτ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  rcases Set.eq_empty_or_nonempty A with hA | hA
  · have : prSet A = 0 := by unfold prSet prX; rw [hA]; simp
    rw [this, zero_mul]; exact (Real.exp_pos _).le
  set W : Cube N → Fin N → ℝ := fun x i => min (pm (D x) i) (γ / m) with hW
  have hW0 : ∀ x i, 0 ≤ W x i := fun x i =>
    le_min (prS_nonneg (D x) (hD x).1.1 _) (by positivity)
  have hWt : ∀ x, ∑ i, W x i ≤ t := by
    intro x
    exact (Finset.sum_le_sum (fun i _ => min_le_left _ _)).trans (sum_pm_le (D x) (hD x).1 t (hD x).2)
  have hT := talagrand_cor N A W hW0 t hWt (γ / m) (τ - γ) (by positivity) (by linarith)
  have hincl : prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
      prX (fun x => (∀ i, W x i ≤ γ / m) ∧ τ - γ ≤ distWSet (W x) x A) := by
    apply prX_mono'
    rintro x ⟨hdist, hsp⟩
    refine ⟨fun i => min_le_right _ _, ?_⟩
    unfold distWSet
    apply le_csInf (hA.image _)
    rintro _ ⟨y, hy, rfl⟩
    have h1 := distD_le (D x) (hD x).1.1 m hm1 hmN γ hγ hsp x y
    have hbdd : BddBelow ((fun y => distD (D x) x y) '' A) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨z, _, rfl⟩
      exact prS_nonneg (D x) (hD x).1.1 _
    have h2 : distDSet (D x) x A ≤ distD (D x) x y := csInf_le hbdd ⟨y, hy, rfl⟩
    show τ - γ ≤ distW (W x) x y
    have : distW (W x) x y = distW (fun i => min (pm (D x) i) (γ / m)) x y := rfl
    linarith
  have hprA0 : 0 ≤ prSet A := by unfold prSet prX; positivity
  have hexp : -(1 / 4 * (τ - γ) ^ 2 / (γ / m * t)) = -(1 / 4 * (τ - γ) ^ 2 * m / (γ * t)) := by
    rcases Nat.eq_zero_or_pos t with ht0 | htpos
    · rw [ht0]; simp
    · have htR : (0 : ℝ) < t := by exact_mod_cast htpos
      field_simp
  rw [hexp] at hT
  calc prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ)
      ≤ prSet A * prX (fun x => (∀ i, W x i ≤ γ / m) ∧ τ - γ ≤ distWSet (W x) x A) :=
        mul_le_mul_of_nonneg_left hincl hprA0
    _ ≤ _ := hT

namespace L74

open C64 L62 L72

variable {N t d : ℕ}

lemma unionLaw_nil (S : Finset (Fin N)) : unionLaw ([] : List (SetDist N)) S = if S = ∅ then 1 else 0 := by
  classical
  simp only [unionLaw]

lemma unionLaw_cons (D : SetDist N) (Ds : List (SetDist N)) (S : Finset (Fin N)) :
    unionLaw (D :: Ds) S = ∑ p : Finset (Fin N) × Finset (Fin N),
      if p.1 ∪ p.2 = S then D p.1 * unionLaw Ds p.2 else 0 := by
  classical
  simp only [unionLaw]
  rw [Finset.sum_filter]

lemma unionLaw_props (t : ℕ) : ∀ (Ds : List (SetDist N)),
    (∀ D ∈ Ds, IsSetDist D ∧ SupportedLE D t) →
      IsSetDist (unionLaw Ds) ∧ SupportedLE (unionLaw Ds) (t * Ds.length)
  | [], _ => by
      classical
      refine ⟨⟨fun S => by rw [unionLaw_nil]; split_ifs <;> norm_num, ?_⟩, ?_⟩
      · simp only [unionLaw_nil]
        rw [Finset.sum_ite_eq']; simp
      · intro S hS
        rw [unionLaw_nil, if_neg]
        intro h; rw [h] at hS; simp at hS
  | D :: Ds, h => by
      classical
      have hD := h D (List.mem_cons_self)
      have hDs := unionLaw_props t Ds (fun D' hD' => h D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨⟨hU0, hU1⟩, hUs⟩ := hDs
      obtain ⟨⟨hD0, hD1⟩, hDsupp⟩ := hD
      refine ⟨⟨fun S => ?_, ?_⟩, ?_⟩
      · rw [unionLaw_cons]
        exact Finset.sum_nonneg (fun p _ => by
          split_ifs
          · exact mul_nonneg (hD0 _) (hU0 _)
          · exact le_refl 0)
      · simp only [unionLaw_cons]
        rw [Finset.sum_comm]
        have : ∀ p : Finset (Fin N) × Finset (Fin N),
            (∑ S : Finset (Fin N), if p.1 ∪ p.2 = S then D p.1 * unionLaw Ds p.2 else 0) =
              D p.1 * unionLaw Ds p.2 := by
          intro p; rw [Finset.sum_ite_eq]; simp
        rw [Finset.sum_congr rfl (fun p _ => this p), Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hU1, mul_one]
        exact hD1
      · intro S hS
        rw [unionLaw_cons]
        apply Finset.sum_eq_zero
        intro p _
        split_ifs with hp
        · have hc : S.card ≤ p.1.card + p.2.card := by rw [← hp]; exact Finset.card_union_le _ _
          rw [List.length_cons] at hS
          by_cases h1 : t < p.1.card
          · rw [hDsupp _ h1, zero_mul]
          · have h2 : t * Ds.length < p.2.card := by
              rw [not_lt] at h1
              have : t * (Ds.length + 1) = t * Ds.length + t := by ring
              omega
            rw [hUs _ h2, mul_zero]
        · rfl

/-- the round-`r` set distribution is a distribution supported on sets of size `≤ t` -/
lemma Dx_props (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ d) :
    IsSetDist (A.Dx r x) ∧ SupportedLE (A.Dx r x) t := by
  classical
  refine ⟨⟨fun S => Finset.sum_nonneg (fun _ _ => sq_nonneg _), ?_⟩, ?_⟩
  · unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
    have hsum : ∑ b, ‖(A.psi r x) b‖ ^ 2 = 1 := by
      have hv := psi_norm A x r h1 h2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hv; exact hv
    rw [← hsum]
    exact Finset.sum_fiberwise _ qset _
  · intro S hS
    unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
    apply Finset.sum_eq_zero
    intro b hb
    exfalso
    have := card_qset b
    rw [(Finset.mem_filter.mp hb).2] at this
    omega

lemma projHit_sq_eq (A : ParallelQueryAlg N t d) (x y : Cube N) (r : ℕ) :
    ‖projHit (delta x y) (A.psi r x)‖ ^ 2 = prS (A.Dx r x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
  classical
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [prS_eq]
  unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
  have hfib : ∀ S : Finset (Fin N), (if (∃ i ∈ S, x i ≠ y i) then
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S), ‖(A.psi r x) b‖ ^ 2 else 0) =
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S),
        (if (∃ i ∈ qset b, x i ≠ y i) then ‖(A.psi r x) b‖ ^ 2 else 0) := by
    intro S
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_pos h]
    · symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => hfib S)]
  rw [Finset.sum_fiberwise]
  apply Finset.sum_congr rfl
  intro b _
  unfold projHit
  simp only [PiLp.toLp_apply]
  have hiff : (qset b ∩ delta x y).Nonempty ↔ ∃ i ∈ qset b, x i ≠ y i := by
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
    · rintro ⟨i, hi, hne⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
  by_cases h : ∃ i ∈ qset b, x i ≠ y i
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp

lemma spread_mono (D : SetDist N) (m : ℕ) (γ γ' : ℝ) (h : IsSpread D m γ) (hle : γ ≤ γ') :
    IsSpread D m γ' := by
  rintro ⟨T, hT, hhit⟩
  exact h ⟨T, hT, le_trans hle hhit⟩

end L74

namespace L74

open C64 L62 L72

variable {N t d : ℕ}

lemma supp_mono (D : SetDist N) (a b : ℕ) (h : SupportedLE D a) (hab : a ≤ b) : SupportedLE D b :=
  fun S hS => h S (by omega)

lemma Dquad_props (A : ParallelQueryAlg N t d) (x : Cube N) :
    IsSetDist (A.Dquad d x) ∧ SupportedLE (A.Dquad d x) (t * d ^ 3) := by
  unfold ParallelQueryAlg.Dquad quadLaw
  set Ls := (List.finRange d).flatMap
    (fun k : Fin d => List.replicate ((d - k.val) ^ 2) (A.Dx (k.val + 1) x)) with hLs
  have hmem : ∀ D ∈ Ls, IsSetDist D ∧ SupportedLE D t := by
    intro D hD
    rw [hLs, List.mem_flatMap] at hD
    obtain ⟨k, _, hk⟩ := hD
    rw [List.mem_replicate] at hk
    rw [hk.2]
    exact Dx_props A x (k.val + 1) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := unionLaw_props t Ls hmem
  refine ⟨h1, supp_mono _ _ _ h2 ?_⟩
  apply Nat.mul_le_mul_left
  rw [hLs, List.length_flatMap]
  have : ∀ n ∈ (List.finRange d).map
      (fun k : Fin d => (List.replicate ((d - k.val) ^ 2) (A.Dx (k.val + 1) x)).length), n ≤ d ^ 2 := by
    intro n hn
    rw [List.mem_map] at hn
    obtain ⟨k, _, rfl⟩ := hn
    rw [List.length_replicate]
    exact Nat.pow_le_pow_left (by omega) 2
  have h3 := List.sum_le_card_nsmul _ _ this
  rw [List.length_map, List.length_finRange, smul_eq_mul] at h3
  calc _ ≤ d * d ^ 2 := h3
    _ = d ^ 3 := by ring

lemma prS_congr (D : SetDist N) (P Q : Finset (Fin N) → Prop) (h : ∀ S, P S ↔ Q S) :
    prS D P = prS D Q := by
  classical
  rw [prS_eq, prS_eq]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hP : P S
  · rw [if_pos hP, if_pos ((h S).mp hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP ((h S).mpr hQ))]

lemma key_sep (A : ParallelQueryAlg N t d) (hd : 1 ≤ d) (x y : Cube N) (hx : x ∈ A.RejSet)
    (hy : y ∈ A.AccSet) : 1 / 432 ≤ distD (A.Dquad d x) x y := by
  have hc76 := claim_7_6 N t d A x d hd le_rfl y
  have hdist : distD (A.Dquad d x) x y = prS (A.Dquad d x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
    unfold distD
    apply prS_congr
    intro S
    constructor
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
    · rintro ⟨i, hi, hne⟩
      exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
  rw [hdist]
  have hsum : ∑ r' ∈ Finset.Icc 1 d, Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) =
      ∑ r' ∈ Finset.Icc 1 d, ‖projHit (delta x y) (A.psi r' x)‖ := by
    apply Finset.sum_congr rfl
    intro r' _
    rw [← projHit_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have h1 := final_chain A hd x y
  have h2 := sep A hd x y hx hy
  have h3 : 1 / 6 ≤ ‖A.finalState x - A.finalState y‖ := by
    have h0 := norm_nonneg (A.finalState x - A.finalState y)
    nlinarith
  have h4 : 1 / 12 ≤ ∑ r' ∈ Finset.Icc 1 d, Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) := by
    rw [hsum]; linarith
  have h5 : 1 / 144 ≤ min 1 ((∑ r' ∈ Finset.Icc 1 d,
      Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) := by
    apply le_min (by norm_num)
    nlinarith
  linarith

end L74

namespace L74

lemma prX_le_one {N : ℕ} (P : Cube N → Prop) : prX P ≤ 1 := by
  classical
  unfold prX
  rw [div_le_one (by positivity)]
  have := Finset.card_filter_le (Finset.univ : Finset (Cube N)) P
  have h2 : (Finset.univ : Finset (Cube N)).card = 2 ^ N := by simp
  rw [h2] at this
  exact_mod_cast this

end L74


namespace L73

open C64 L62 L72 L74

attribute [local instance] Classical.propDecidable

variable {N t d : ℕ}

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

lemma prS_Dx_eq (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (P : Finset (Fin N) → Prop) :
    prS (A.Dx r x) P = ∑ b, (if P (qset b) then ‖(A.psi r x) b‖ ^ 2 else 0) := by
  classical
  rw [prS_eq]
  unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
  have hfib : ∀ S : Finset (Fin N), (if P S then
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S), ‖(A.psi r x) b‖ ^ 2 else 0) =
      ∑ b ∈ Finset.univ.filter (fun b : QBasis N t A.anc => qset b = S),
        (if P (qset b) then ‖(A.psi r x) b‖ ^ 2 else 0) := by
    intro S
    split_ifs with h
    · apply Finset.sum_congr rfl
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_pos h]
    · symm
      apply Finset.sum_eq_zero
      intro b hb
      rw [(Finset.mem_filter.mp hb).2, if_neg h]
  rw [Finset.sum_congr rfl (fun S _ => hfib S)]
  exact Finset.sum_fiberwise _ qset _

lemma fT_eq (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (T : Finset (Fin N)) :
    prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) = ‖projHit T (A.psi r x)‖ ^ 2 := by
  classical
  rw [prS_Dx_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro b _
  unfold projHit
  simp only [PiLp.toLp_apply]
  split_ifs <;> simp

lemma w_eq_prS (A : ParallelQueryAlg N t d) (i : Fin N) (r : ℕ) (x : Cube N) :
    A.w i r x = prS (A.Dx r x) (fun S => i ∈ S) := by
  classical
  rw [prS_Dx_eq]
  unfold ParallelQueryAlg.w
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  congr

lemma sqrt_fT_lip (A : ParallelQueryAlg N t d) (r : ℕ) (T : Finset (Fin N)) (x y : Cube N) :
    |Real.sqrt (prS (A.Dx r x) (fun S => (S ∩ T).Nonempty)) -
      Real.sqrt (prS (A.Dx r y) (fun S => (S ∩ T).Nonempty))| ≤ ‖A.psi r x - A.psi r y‖ := by
  rw [fT_eq, fT_eq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  calc |‖projHit T (A.psi r x)‖ - ‖projHit T (A.psi r y)‖|
      ≤ ‖projHit T (A.psi r x) - projHit T (A.psi r y)‖ := abs_norm_sub_norm_le _ _
    _ = ‖projHit T (A.psi r x - A.psi r y)‖ := by rw [projHit_sub]
    _ ≤ ‖A.psi r x - A.psi r y‖ := projHit_le _ _

lemma Dquad_props_r (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ) (hr : r ≤ d) :
    IsSetDist (A.Dquad r x) ∧ SupportedLE (A.Dquad r x) (t * r ^ 3) := by
  unfold ParallelQueryAlg.Dquad quadLaw
  set Ls := (List.finRange r).flatMap
    (fun k : Fin r => List.replicate ((r - k.val) ^ 2) (A.Dx (k.val + 1) x)) with hLs
  have hmem : ∀ D ∈ Ls, IsSetDist D ∧ SupportedLE D t := by
    intro D hD
    rw [hLs, List.mem_flatMap] at hD
    obtain ⟨k, _, hk⟩ := hD
    rw [List.mem_replicate] at hk
    rw [hk.2]
    exact Dx_props A x (k.val + 1) (by omega) (by omega)
  obtain ⟨h1, h2⟩ := unionLaw_props t Ls hmem
  refine ⟨h1, supp_mono _ _ _ h2 ?_⟩
  apply Nat.mul_le_mul_left
  rw [hLs, List.length_flatMap]
  have : ∀ n ∈ (List.finRange r).map
      (fun k : Fin r => (List.replicate ((r - k.val) ^ 2) (A.Dx (k.val + 1) x)).length), n ≤ r ^ 2 := by
    intro n hn
    rw [List.mem_map] at hn
    obtain ⟨k, _, rfl⟩ := hn
    rw [List.length_replicate]
    exact Nat.pow_le_pow_left (by omega) 2
  have h3 := List.sum_le_card_nsmul _ _ this
  rw [List.length_map, List.length_finRange, smul_eq_mul] at h3
  calc _ ≤ r * r ^ 2 := h3
    _ = r ^ 3 := by ring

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

lemma prX_eq {N : ℕ} (P : Cube N → Prop) [DecidablePred P] :
    prX P = ((Finset.univ.filter P).card : ℝ) / 2 ^ N := by
  unfold prX
  congr

lemma prX_exists_set {N : ℕ} {ι : Type} (S : Finset ι) (Q : ι → Cube N → Prop) :
    prX (fun x => ∃ T ∈ S, Q T x) ≤ ∑ T ∈ S, prX (Q T) := by
  classical
  rw [prX_eq]
  simp only [prX_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : Finset.univ.filter (fun x => ∃ T ∈ S, Q T x) ⊆
      S.biUnion (fun T => Finset.univ.filter (Q T)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  exact_mod_cast h2

end L73

namespace L73

open C64 L62 L72 L74

variable {N t d : ℕ}

lemma perT (c₇ : ℝ) (hc₇ : 0 < c₇)
    (h72 : ∀ (N t : ℕ) (A : Set (Cube N)) (D : Cube N → SetDist N),
      (∀ x, IsSetDist (D x) ∧ SupportedLE (D x) t) → ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ γ τ : ℝ, 0 < γ → γ < τ →
        prSet A * prX (fun x => τ ≤ distDSet (D x) x A ∧ IsSpread (D x) m γ) ≤
          Real.exp (-(c₇ * (τ - γ) ^ 2 * m / (γ * t))))
    (A : ParallelQueryAlg N t d) (m : ℕ → ℕ) (γ : ℕ → ℝ)
    (hm : ∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N)
    (hmono : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁)
    (r : ℕ) (hr2 : 2 ≤ r) (hrd : r ≤ d) (η : ℝ) (hreg : A.IsRegular η)
    (hη : η ≤ γ r / (4 * m r))
    (hC : 384 * ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 ≤ γ r)
    (hγ0 : 0 < γ r) (hγ1 : γ r ≤ 1) (ht : 1 ≤ t) (T : Finset (Fin N)) (hT : T.card = m r) :
    prX (fun x => γ r ≤ prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ∧ x ∈ A.Good7 m γ (r - 1)) ≤
      Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
  set f : Cube N → ℝ := fun x => prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) with hf
  have hD : ∀ x, ∀ S, 0 ≤ A.Dx r x S := fun x S => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hf0 : ∀ x, 0 ≤ f x := fun x => prS_nonneg _ (hD x) _
  have hr1 : 1 ≤ r := by omega
  have hmr := hm r (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)
  have hmr1 := hm (r - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr2
  -- the mean of f
  have hEf : EX f ≤ γ r / 4 := by
    have h1 : ∀ x, f x ≤ ∑ i ∈ T, A.w i r x := by
      intro x
      rw [hf]; simp only
      refine (prS_union_bound _ (hD x) T).trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro i _
      rw [w_eq_prS]; rfl
    have h2 : EX f ≤ ∑ i ∈ T, EX (fun x => A.w i r x) := by
      unfold EX
      rw [← Finset.sum_div, Finset.sum_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Finset.sum_le_sum (fun x _ => h1 x)
    have h3 : ∑ i ∈ T, EX (fun x => A.w i r x) ≤ ∑ i ∈ T, η :=
      Finset.sum_le_sum (fun i _ => Ew_le A η hreg i r hr1 hrd)
    rw [Finset.sum_const, hT, nsmul_eq_mul] at h3
    have hmR : (1 : ℝ) ≤ m r := by exact_mod_cast hmr.1
    have h4 : (m r : ℝ) * η ≤ γ r / 4 := by
      rw [le_div_iff₀ (by positivity)] at hη
      nlinarith
    linarith
  -- Markov
  have hM : prX (fun x => γ r ≤ f x) ≤ 1 / 4 := by
    have := prX_markov f hf0 (γ r) hγ0
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have hsub0 : prX (fun x => γ r ≤ f x ∧ x ∈ A.Good7 m γ (r - 1)) ≤ prX (fun x => γ r ≤ f x) :=
    prX_mono' _ _ (fun x hx => hx.1)
  set Z := c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3) with hZ
  by_cases hZ2 : Z ≤ Real.log 2
  · have : 1 / 2 ≤ Real.exp (-Z) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [not_le] at hZ2
  -- the typical set
  set S : Set (Cube N) := {y | f y ≤ γ r / 2} with hS
  have hSprob : 1 / 2 ≤ prSet S := by
    have h1 := prX_markov f hf0 (γ r / 2) (by positivity)
    have h2 : prX (fun x => γ r / 2 ≤ f x) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have h3 : prX (fun x => ¬ (x ∈ S)) ≤ prX (fun x => γ r / 2 ≤ f x) := by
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
  have hT72 := h72 N (t * (r - 1) ^ 3) S (fun x => A.Dquad (r - 1) x)
    (fun x => Dquad_props_r A x (r - 1) (by omega)) (m (r - 1)) hmr1.1 hmr1.2
    (γ r / 384) (γ r / 192) (by positivity) (by linarith)
  -- inclusion
  have hincl : prX (fun x => γ r ≤ f x ∧ x ∈ A.Good7 m γ (r - 1)) ≤
      prX (fun x => γ r / 192 ≤ distDSet (A.Dquad (r - 1) x) x S ∧
        IsSpread (A.Dquad (r - 1) x) (m (r - 1)) (γ r / 384)) := by
    apply prX_mono'
    rintro x ⟨hx, hxG⟩
    refine ⟨?_, ?_⟩
    · unfold distDSet
      apply le_csInf (hSne.image _)
      rintro _ ⟨y, hy, rfl⟩
      have hyS : f y ≤ γ r / 2 := hy
      have hlip := sqrt_fT_lip A r T x y
      have hsx : Real.sqrt (γ r) ≤ Real.sqrt (f x) := Real.sqrt_le_sqrt hx
      have hsy : Real.sqrt (f y) ≤ 3 / 4 * Real.sqrt (γ r) := by
        have h1 : Real.sqrt (f y) ≤ Real.sqrt (γ r / 2) := Real.sqrt_le_sqrt hyS
        have h2 : Real.sqrt (γ r / 2) ≤ 3 / 4 * Real.sqrt (γ r) := by
          rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2)]
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
          have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          have h0 := Real.sqrt_nonneg (γ r)
          nlinarith
        linarith
      have hgap : Real.sqrt (γ r) / 4 ≤ ‖A.psi r x - A.psi r y‖ := by
        rw [abs_le] at hlip
        simp only [hf] at hsx hsy
        linarith [hlip.2]
      have hchain := chain A x y r hr1 hrd
      have hIco : Finset.Ico 1 r = Finset.Icc 1 (r - 1) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco] at hchain
      have hsum : ∑ r' ∈ Finset.Icc 1 (r - 1), Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) =
          ∑ r' ∈ Finset.Icc 1 (r - 1), ‖projHit (delta x y) (A.psi r' x)‖ := by
        apply Finset.sum_congr rfl
        intro r' _
        rw [← projHit_sq_eq, Real.sqrt_sq (norm_nonneg _)]
      have h8 : Real.sqrt (γ r) / 8 ≤ ∑ r' ∈ Finset.Icc 1 (r - 1),
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i)) := by
        rw [hsum]; linarith
      have hsq : γ r / 64 ≤ (∑ r' ∈ Finset.Icc 1 (r - 1),
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2 := by
        have h0 : 0 ≤ Real.sqrt (γ r) / 8 := by positivity
        have := pow_le_pow_left₀ h0 h8 2
        rw [div_pow, Real.sq_sqrt hγ0.le] at this
        linarith
      have hc76 := claim_7_6 N t d A x (r - 1) (by omega) (by omega) y
      have hmin : γ r / 64 ≤ min 1 ((∑ r' ∈ Finset.Icc 1 (r - 1),
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) :=
        le_min (by linarith) hsq
      have hdist : distD (A.Dquad (r - 1) x) x y =
          prS (A.Dquad (r - 1) x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
        unfold distD
        apply prS_congr
        intro S
        constructor
        · rintro ⟨i, hi⟩
          rw [Finset.mem_inter] at hi
          exact ⟨i, hi.1, by unfold delta at hi; simpa using hi.2⟩
        · rintro ⟨i, hi, hne⟩
          exact ⟨i, Finset.mem_inter.mpr ⟨hi, by unfold delta; simp [hne]⟩⟩
      show γ r / 192 ≤ distD (A.Dquad (r - 1) x) x y
      rw [hdist]
      linarith
    · have hsp := proposition_7_7 N t d A m γ hm hmono (r - 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) x hxG
      apply spread_mono _ _ _ _ hsp
      have heq : ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * (((r - 1 : ℕ) : ℝ) - r' + 1) ^ 2 =
          ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 := by
        apply Finset.sum_congr rfl
        intro r' _
        rw [Nat.cast_sub hr1]; push_cast; ring
      rw [heq]
      linarith
  have hexpeq : -(c₇ * (γ r / 192 - γ r / 384) ^ 2 * (m (r - 1) : ℝ) /
      (γ r / 384 * ((t * (r - 1) ^ 3 : ℕ) : ℝ))) =
      -(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3)) := by
    push_cast [Nat.cast_sub hr1]
    have h1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    field_simp
    ring
  rw [hexpeq] at hT72
  have hprS0 : 0 < prSet S := by linarith
  have h0 : 0 ≤ prX (fun x => γ r / 192 ≤ distDSet (A.Dquad (r - 1) x) x S ∧
      IsSpread (A.Dquad (r - 1) x) (m (r - 1)) (γ r / 384)) := by unfold prX; positivity
  have hE2 : prX (fun x => γ r / 192 ≤ distDSet (A.Dquad (r - 1) x) x S ∧
      IsSpread (A.Dquad (r - 1) x) (m (r - 1)) (γ r / 384)) ≤
      2 * Real.exp (-(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3))) := by nlinarith
  have hexp2 : 2 * Real.exp (-(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3))) ≤
      Real.exp (-Z) := by
    have hY : 2 * Z ≤ c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3) := by
      rw [hZ]
      have hr3 : ((r : ℝ) - 1) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hpos1 : 0 < t * ((r : ℝ) - 1) ^ 3 := by
        have : (0 : ℝ) < (r : ℝ) - 1 := by linarith
        positivity
      have hnum : 0 ≤ c₇ / 384 * γ r * m (r - 1) := by positivity
      rw [show 2 * (c₇ / 768 * γ r * ↑(m (r - 1)) / (↑t * ↑r ^ 3)) =
        c₇ / 384 * γ r * ↑(m (r - 1)) / (↑t * ↑r ^ 3) by ring]
      apply div_le_div_of_nonneg_left hnum hpos1
      exact mul_le_mul_of_nonneg_left hr3 (by positivity)
    calc 2 * Real.exp (-(c₇ / 384 * γ r * m (r - 1) / (t * ((r : ℝ) - 1) ^ 3)))
        ≤ 2 * Real.exp (-(2 * Z)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log 2 - 2 * Z) := by
          rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg]; field_simp
      _ ≤ Real.exp (-Z) := Real.exp_le_exp.mpr (by linarith)
  linarith

end L73

open C64 L62 L72 L74 L73 in
theorem solution : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d)
    (m : ℕ → ℕ) (γ : ℕ → ℝ), (∀ r ∈ Finset.Icc 1 d, 1 ≤ m r ∧ m r ≤ N) →
    (∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ d → m r₂ ≤ m r₁) →
    ∀ r : ℕ, 2 ≤ r → r ≤ d → ∀ η : ℝ, A.IsRegular η → η ≤ γ r / (4 * m r) →
      C * ∑ r' ∈ Finset.Icc 1 (r - 1), γ r' * ((r : ℝ) - r') ^ 2 ≤ γ r →
      prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
        (N.choose (m r) : ℝ) * Real.exp (-(c * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
  obtain ⟨c₇, hc₇, h72⟩ := L72.main
  refine ⟨384, c₇ / 768, by norm_num, by positivity, ?_⟩
  intro N t d A m γ hm hmono r hr2 hrd η hreg hη hC
  have hr1 : 1 ≤ r := by omega
  have hmr := hm r (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)
  have hchoose : (1 : ℝ) ≤ (N.choose (m r) : ℝ) := by
    exact_mod_cast Nat.choose_pos hmr.2
  have hprob1 : prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤ 1 := L74.prX_le_one _
  have htrivial : Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) = 1 →
      prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
        (N.choose (m r) : ℝ) * Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
    intro h; rw [h, mul_one]; linarith
  -- t = 0
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · apply htrivial
    have : (t : ℝ) * (r : ℝ) ^ 3 = 0 := by rw [show (t : ℝ) = 0 by exact_mod_cast ht0]; ring
    rw [this, div_zero, neg_zero, Real.exp_zero]
  -- γ r ≤ 0
  have hNpos : 1 ≤ N := le_trans hmr.1 hmr.2
  have hEW0 : 0 ≤ η := by
    have i0 : Fin N := ⟨0, by omega⟩
    refine le_trans ?_ (hreg i0)
    unfold ParallelQueryAlg.EW EX ParallelQueryAlg.W
    apply div_nonneg (Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun r _ => w_nonneg A i0 r x)))
    positivity
  by_cases hγ0 : γ r ≤ 0
  · have hmR : (0 : ℝ) < m r := by exact_mod_cast hmr.1
    have hγz : γ r = 0 := by
      have h4 : 0 ≤ γ r / (4 * m r) := le_trans hEW0 hη
      have h6 : (0 : ℝ) < 4 * m r := by positivity
      have h5 : 0 ≤ γ r := by
        have := mul_nonneg h4 h6.le
        rwa [div_mul_cancel₀ _ h6.ne'] at this
      exact le_antisymm hγ0 h5
    apply htrivial
    rw [hγz]; simp
  rw [not_le] at hγ0
  -- γ r > 1: the bad set is empty
  by_cases hγ1 : 1 < γ r
  · have : prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) = 0 := by
      unfold prSet
      apply prX_eq_zero
      rintro x ⟨⟨T, _, hT⟩, _⟩
      have hle : prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ≤ 1 := by
        have hDx := Dx_props A x r hr1 hrd
        calc prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ≤ prS (A.Dx r x) (fun _ => True) :=
              prS_mono _ hDx.1.1 _ _ (fun _ _ => trivial)
          _ = 1 := by
              classical
              rw [prS_eq]; simp only [if_true]; exact hDx.1.2
      linarith
    rw [this]; positivity
  rw [not_lt] at hγ1
  -- union over the hitting sets
  have hsub : prSet (A.Bad7 m γ r ∩ A.Good7 m γ (r - 1)) ≤
      prX (fun x => ∃ T ∈ Finset.powersetCard (m r) (Finset.univ : Finset (Fin N)),
        γ r ≤ prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ∧ x ∈ A.Good7 m γ (r - 1)) := by
    unfold prSet
    apply prX_mono'
    rintro x ⟨⟨T, hTc, hT⟩, hxG⟩
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩, hT, hxG⟩
  refine hsub.trans ((prX_exists_set _ _).trans ?_)
  calc ∑ T ∈ Finset.powersetCard (m r) (Finset.univ : Finset (Fin N)),
        prX (fun x => γ r ≤ prS (A.Dx r x) (fun S => (S ∩ T).Nonempty) ∧ x ∈ A.Good7 m γ (r - 1))
      ≤ ∑ T ∈ Finset.powersetCard (m r) (Finset.univ : Finset (Fin N)),
          Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
        apply Finset.sum_le_sum
        intro T hT
        exact perT c₇ hc₇ h72 A m γ hm hmono r hr2 hrd η hreg hη hC hγ0 hγ1 htpos T
          (Finset.mem_powersetCard.mp hT).2
    _ = (N.choose (m r) : ℝ) * Real.exp (-(c₇ / 768 * γ r * m (r - 1) / (t * (r : ℝ) ^ 3))) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
