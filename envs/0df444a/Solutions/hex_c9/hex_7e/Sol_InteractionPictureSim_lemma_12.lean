-- Prove2me | solution 1 for InteractionPictureSim.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-18T02:41:16.157617+00:00
-- url     : https://prove2.me/submissions/bf748774-37ae-44d6-b861-8ab7eeba7bd7

import Definitions.hex_4f.hex_98.Def_InteractionPictureSim_RiemannSum
open scoped Matrix.Norms.L2Operator BigOperators Topology
open MeasureTheory Set Filter
noncomputable section
namespace InteractionPictureSim.DysonProof

variable {N : ℕ}

theorem norm_identity_le : ‖(1 : Mat N)‖ ≤ 1 := by
  cases N with
  | zero =>
    have hz : (1 : Mat 0) = 0 := by ext i; exact Fin.elim0 i
    simp [hz]
  | succ n => simp

theorem norm_le_max {H : ℝ → Mat N} {t : ℝ} (_ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖H s‖ ≤ maxNorm H t := by
  exact le_csSup ((isCompact_Icc.image_of_continuousOn hH.norm).bddAbove) ⟨s, hs, rfl⟩

theorem max_nonneg {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) : 0 ≤ maxNorm H t :=
  (norm_nonneg (H 0)).trans (norm_le_max ht hH ⟨le_rfl, ht⟩)

theorem dyson_continuous {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (n : ℕ) :
    ContinuousOn (dysonTerm H n) (Icc 0 t) := by
  induction n with
  | zero => simpa only [dysonTerm] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : Mat N)) (Icc 0 t))
  | succ n ih =>
    have hi : IntegrableOn (fun s => H s * dysonTerm H n s) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact ContinuousOn.integrableOn_Icc (hH.mul ih)
    simpa only [dysonTerm, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval hi


end InteractionPictureSim.DysonProof

namespace InteractionPictureSim.DiscretizationProof
open InteractionPictureSim.DysonProof
variable {N : ℕ}

theorem dyson_norm {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (k : ℕ) :
    ∀ s ∈ Icc 0 t, ‖dysonTerm H k s‖ ≤ (maxNorm H t*s)^k/k.factorial := by
  let A := maxNorm H t
  have hA : 0 ≤ A := max_nonneg ht hH
  induction k with
  | zero =>
    intro s hs
    simpa only [dysonTerm, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      using (norm_identity_le (N := N))
  | succ k ih =>
    intro s hs
    rw [dysonTerm]
    calc
      _ ≤ ∫ r in 0..s, A*((A*r)^k/k.factorial) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hs.1
        · exact Filter.Eventually.of_forall (fun r hr =>
            (norm_mul_le _ _).trans (mul_le_mul
              (norm_le_max ht hH ⟨hr.1.le, hr.2.trans hs.2⟩)
              (ih r ⟨hr.1.le, hr.2.trans hs.2⟩) (norm_nonneg _) hA))
        · exact (continuous_const.mul
            (((continuous_const.mul continuous_id).pow k).div_const _)).intervalIntegrable 0 s
      _ = (A*s)^(k+1)/(k+1).factorial := by
        simp_rw [mul_pow]
        have hx (r : ℝ) : A*(A^k*r^k/k.factorial) = (A*A^k/k.factorial)*r^k := by ring
        simp_rw [hx]
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero k), sub_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp

theorem dyson_norm_sum {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (K : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (∑ k ∈ Finset.range K, ‖dysonTerm H k s‖) ≤ Real.exp (maxNorm H t*s) := by
  calc
    _ ≤ ∑ k ∈ Finset.range K, (maxNorm H t*s)^k/k.factorial :=
      Finset.sum_le_sum (fun k _ => dyson_norm ht hH k s hs)
    _ ≤ _ := Real.sum_le_exp_of_nonneg (mul_nonneg (max_nonneg ht hH) hs.1) K

theorem norm_variation {H : ℝ → Mat N} {t : ℝ} (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Icc 0 t))
    (hHdot : IntervalIntegrable (fun s => ‖derivWithin H (Icc 0 t) s‖) volume 0 t)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    ‖H b-H a‖ ≤ ∫ r in a..b, ‖derivWithin H (Icc 0 t) r‖ := by
  apply norm_sub_le_integral_of_norm_deriv_le_of_le hab
    (hH.continuousOn.mono (Icc_subset_Icc ha hb))
    (hH.mono (fun r hr => ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩))
  · apply Filter.Eventually.of_forall
    intro r hr
    have hd := ((hH r ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds (ha.trans_lt hr.1) (hr.2.trans_le hb))).deriv
    rw [hd]
  · apply hHdot.mono_set
    simp only [uIcc_of_le hab, uIcc_of_le ht.le]
    exact Icc_subset_Icc ha hb

theorem int_segment {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {t a b : ℝ}
    (hf : ContinuousOn f (Icc 0 t)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (hf.mono (Icc_subset_Icc ha hb))

theorem dyson_increment {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    dysonTerm H (k+1) b-dysonTerm H (k+1) a =
      ∫ r in a..b, H r*dysonTerm H k r := by
  have hi0a : IntervalIntegrable (fun r => H r*dysonTerm H k r) volume 0 a :=
    int_segment (hH.mul (dyson_continuous ht hH k)) le_rfl ha (hab.trans hb)
  have hiab : IntervalIntegrable (fun r => H r*dysonTerm H k r) volume a b :=
    int_segment (hH.mul (dyson_continuous ht hH k)) ha hab hb
  change (∫ r in 0..b, H r*dysonTerm H k r)-
    (∫ r in 0..a, H r*dysonTerm H k r) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi0a hiab]
  abel

theorem dyson_variation_sum {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (K : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    (∑ k ∈ Finset.range K, ‖dysonTerm H k b-dysonTerm H k a‖) ≤
      maxNorm H t*(b-a)*Real.exp (maxNorm H t*b) := by
  let A := maxNorm H t
  have hA : 0 ≤ A := max_nonneg ht hH
  cases K with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ K =>
    rw [Finset.sum_range_succ']
    change (∑ k ∈ Finset.range K, ‖dysonTerm H (k+1) b-dysonTerm H (k+1) a‖)+‖(1:Mat N)-1‖ ≤ _
    simp only [sub_self, norm_zero, add_zero]
    simp_rw [dyson_increment ht hH _ ha hab hb]
    have hi (k : ℕ) : IntervalIntegrable (fun r => A*‖dysonTerm H k r‖) volume a b :=
      int_segment (continuousOn_const.mul (dyson_continuous ht hH k).norm) ha hab hb
    calc
      _ ≤ ∑ k ∈ Finset.range K, ∫ r in a..b, A*‖dysonTerm H k r‖ := by
        apply Finset.sum_le_sum
        intro k _
        apply intervalIntegral.norm_integral_le_of_norm_le hab
        · exact Filter.Eventually.of_forall (fun r hr =>
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (norm_le_max ht hH ⟨ha.trans hr.1.le,hr.2.trans hb⟩) (norm_nonneg _)))
        · exact hi k
      _ = ∫ r in a..b, A*(∑ k ∈ Finset.range K, ‖dysonTerm H k r‖) := by
        rw [← intervalIntegral.integral_finsetSum (fun k _ => hi k)]
        simp only [Finset.mul_sum]
      _ ≤ ∫ r in a..b, A*Real.exp (A*b) := by
        apply intervalIntegral.integral_mono_on hab
        · exact int_segment (continuousOn_const.mul
            (continuousOn_finsetSum _ (fun k _ => (dyson_continuous ht hH k).norm))) ha hab hb
        · exact continuous_const.intervalIntegrable a b
        · intro r hr
          apply mul_le_mul_of_nonneg_left _ hA
          exact (dyson_norm_sum ht hH K ⟨ha.trans hr.1,hr.2.trans hb⟩).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hA))
      _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

def speed (H : ℝ → Mat N) (t r : ℝ) : ℝ := ‖derivWithin H (Icc 0 t) r‖

theorem speed_integrable {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hi : IntervalIntegrable (speed H t) volume 0 t) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    IntervalIntegrable (speed H t) volume a b := by
  apply hi.mono_set
  simp only [uIcc_of_le ht, uIcc_of_le hab]
  exact Icc_subset_Icc ha hb

theorem product_variation_sum {H : ℝ → Mat N} {t : ℝ} (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Icc 0 t))
    (hi : IntervalIntegrable (speed H t) volume 0 t) (K : ℕ) {a r b : ℝ}
    (ha : 0 ≤ a) (har : a ≤ r) (hrb : r ≤ b) (hb : b ≤ t) :
    (∑ k ∈ Finset.range K, ‖H r*dysonTerm H k r-H a*dysonTerm H k a‖) ≤
      Real.exp (maxNorm H t*b)*((∫ u in a..b, speed H t u)+maxNorm H t^2*(r-a)) := by
  let A := maxNorm H t
  let G := ∫ u in a..b, speed H t u
  have hA : 0 ≤ A := max_nonneg ht.le hH.continuousOn
  have hab := har.trans hrb
  have hr : r ∈ Icc 0 t := ⟨ha.trans har,hrb.trans hb⟩
  have hvar : ‖H r-H a‖ ≤ G := by
    refine (norm_variation ht hH hi ha har (hrb.trans hb)).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl har hrb
      (Filter.Eventually.of_forall (fun u => norm_nonneg _))
      (speed_integrable ht.le hi ha hab hb)
  have hG : 0 ≤ G := (norm_nonneg _).trans hvar
  have he : Real.exp (A*r) ≤ Real.exp (A*b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrb hA)
  have hnorm : (∑ k ∈ Finset.range K, ‖dysonTerm H k r‖) ≤ Real.exp (A*b) :=
    (dyson_norm_sum ht.le hH.continuousOn K hr).trans he
  have hdif : (∑ k ∈ Finset.range K, ‖dysonTerm H k r-dysonTerm H k a‖) ≤
      A*(r-a)*Real.exp (A*b) :=
    (dyson_variation_sum ht.le hH.continuousOn K ha har (hrb.trans hb)).trans
      (mul_le_mul_of_nonneg_left he (mul_nonneg hA (sub_nonneg.mpr har)))
  calc
    _ ≤ ∑ k ∈ Finset.range K, (‖H r-H a‖*‖dysonTerm H k r‖+
      A*‖dysonTerm H k r-dysonTerm H k a‖) := by
      apply Finset.sum_le_sum
      intro k _
      have heq : H r*dysonTerm H k r-H a*dysonTerm H k a =
          (H r-H a)*dysonTerm H k r+H a*(dysonTerm H k r-dysonTerm H k a) := by noncomm_ring
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_le_max ht.le hH.continuousOn ⟨ha,hab.trans hb⟩) (norm_nonneg _))))
    _ = ‖H r-H a‖*(∑ k ∈ Finset.range K, ‖dysonTerm H k r‖)+
        A*(∑ k ∈ Finset.range K, ‖dysonTerm H k r-dysonTerm H k a‖) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ G*Real.exp (A*b)+A*(A*(r-a)*Real.exp (A*b)) :=
      add_le_add (mul_le_mul hvar hnorm (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hG)
        (mul_le_mul_of_nonneg_left hdif hA)
    _ = _ := by ring

def localDefect (H : ℝ → Mat N) (k : ℕ) (a b : ℝ) : Mat N :=
  dysonTerm H (k+1) b-dysonTerm H (k+1) a-(b-a) • (H a*dysonTerm H k a)

theorem localDefect_integral {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (k : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    localDefect H k a b = ∫ r in a..b, H r*dysonTerm H k r-H a*dysonTerm H k a := by
  have hint : IntervalIntegrable (fun r => H r*dysonTerm H k r) volume a b :=
    int_segment (hH.mul (dyson_continuous ht hH k)) ha hab hb
  rw [localDefect, dyson_increment ht hH k ha hab hb,
    intervalIntegral.integral_sub hint (continuous_const.intervalIntegrable a b),
    intervalIntegral.integral_const]

theorem affine_integral (C G A a b : ℝ) :
    (∫ r in a..b, C*(G+A^2*(r-a))) = C*((b-a)*G+A^2*(b-a)^2/2) := by
  rw [intervalIntegral.integral_const_mul]
  have heq : (fun r : ℝ => G+A^2*(r-a)) = fun r => (G-A^2*a)+A^2*r := by
    funext r
    ring
  have hc : IntervalIntegrable (fun _ : ℝ => G-A^2*a) volume a b := continuous_const.intervalIntegrable a b
  have hl : IntervalIntegrable (fun r : ℝ => A^2*r) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [heq, intervalIntegral.integral_add hc hl, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

theorem localDefect_sum_bound {H : ℝ → Mat N} {t : ℝ} (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Icc 0 t))
    (hi : IntervalIntegrable (speed H t) volume 0 t) (K : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    (∑ k ∈ Finset.range K, ‖localDefect H k a b‖) ≤
      Real.exp (maxNorm H t*b)*((b-a)*(∫ u in a..b, speed H t u)+maxNorm H t^2*(b-a)^2/2) := by
  have hint (k : ℕ) : IntervalIntegrable
      (fun r => ‖H r*dysonTerm H k r-H a*dysonTerm H k a‖) volume a b :=
    int_segment ((hH.continuousOn.mul (dyson_continuous ht.le hH.continuousOn k)).sub
      continuousOn_const).norm ha hab hb
  simp_rw [localDefect_integral ht.le hH.continuousOn _ ha hab hb]
  calc
    _ ≤ ∑ k ∈ Finset.range K, ∫ r in a..b, ‖H r*dysonTerm H k r-H a*dysonTerm H k a‖ :=
      Finset.sum_le_sum (fun _ _ => intervalIntegral.norm_integral_le_integral_norm hab)
    _ = ∫ r in a..b, ∑ k ∈ Finset.range K, ‖H r*dysonTerm H k r-H a*dysonTerm H k a‖ := by
      rw [← intervalIntegral.integral_finsetSum (fun k _ => hint k)]
    _ ≤ ∫ r in a..b, Real.exp (maxNorm H t*b)*
        ((∫ u in a..b, speed H t u)+maxNorm H t^2*(r-a)) := by
      apply intervalIntegral.integral_mono_on hab
      · exact ContinuousOn.intervalIntegrable_of_Icc hab (continuousOn_finsetSum _ (fun k _ =>
          (((hH.continuousOn.mul (dyson_continuous ht.le hH.continuousOn k)).sub
            continuousOn_const).norm).mono (Icc_subset_Icc ha hb)))
      · exact (continuous_const.mul (continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
      · intro r hr
        exact product_variation_sum ht hH hi K ha hr.1 hr.2 hb
    _ = _ := affine_integral _ _ _ _ _

end InteractionPictureSim.DiscretizationProof

open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
namespace InteractionPictureSim.DiscretizationProof
attribute [local instance] Classical.propDecidable

abbrev Inc (j k : ℕ) := {m : Fin k → Fin j // StrictMono m}

def liftWord {j k : ℕ} (w : Inc j k) : Inc (j+1) k :=
  ⟨fun i => (w.1 i).castSucc, Fin.strictMono_castSucc.comp w.2⟩

def appendWord {j k : ℕ} (w : Inc j k) : Inc (j+1) (k+1) :=
  ⟨Fin.snoc (fun i => (w.1 i).castSucc) (Fin.last j), by
    intro a b hab
    obtain ⟨a,rfl⟩ | rfl := a.eq_castSucc_or_eq_last
    · obtain ⟨b,rfl⟩ | rfl := b.eq_castSucc_or_eq_last
      · simpa using Fin.strictMono_castSucc (w.2 (by simpa using hab))
      · simp
    · exact False.elim (not_lt_of_ge (Fin.le_last _) hab)⟩

def joinWords (j k : ℕ) : Inc j (k+1) ⊕ Inc j k → Inc (j+1) (k+1) :=
  Sum.elim liftWord appendWord

theorem joinWords_injective (j k : ℕ) : Function.Injective (joinWords j k) := by
  rintro (a|a) (b|b) h
  · apply congrArg Sum.inl
    apply Subtype.ext
    funext i
    apply Fin.castSucc_injective
    exact congrArg (fun w : Inc (j+1) (k+1) => w.1 i) h
  · have hh := congrArg (fun w : Inc (j+1) (k+1) => w.1 (Fin.last k)) h
    simp only [joinWords, Sum.elim_inl, Sum.elim_inr, liftWord, appendWord,
      Fin.snoc_last] at hh
    exact False.elim (Fin.castSucc_ne_last _ hh)
  · have hh := congrArg (fun w : Inc (j+1) (k+1) => w.1 (Fin.last k)) h
    simp only [joinWords, Sum.elim_inl, Sum.elim_inr, liftWord, appendWord,
      Fin.snoc_last] at hh
    exact False.elim (Fin.castSucc_ne_last _ hh.symm)
  · apply congrArg Sum.inr
    apply Subtype.ext
    funext i
    apply Fin.castSucc_injective
    simpa only [joinWords, Sum.elim_inr, appendWord, Fin.snoc_castSucc] using
      congrArg (fun w : Inc (j+1) (k+1) => w.1 i.castSucc) h

theorem joinWords_surjective (j k : ℕ) : Function.Surjective (joinWords j k) := by
  intro w
  by_cases hlast : w.1 (Fin.last k) = Fin.last j
  · have hb (i : Fin k) : (w.1 i.castSucc).val < j := by
      have hh := w.2 i.castSucc_lt_last
      rw [hlast] at hh
      exact hh
    let v : Inc j k := ⟨fun i => ⟨(w.1 i.castSucc).val, hb i⟩,
      fun a b hab => w.2 (by simpa using hab)⟩
    refine ⟨Sum.inr v, ?_⟩
    apply Subtype.ext
    funext i
    obtain ⟨i,rfl⟩ | rfl := i.eq_castSucc_or_eq_last
    · apply Fin.ext
      simp [joinWords, appendWord, v]
    · simpa [joinWords, appendWord] using hlast.symm
  · have hb (i : Fin (k+1)) : (w.1 i).val < j := by
      have hh := w.2.monotone (Fin.le_last i)
      have hm := (w.1 (Fin.last k)).isLt
      have hn : (w.1 (Fin.last k)).val ≠ j := by
        intro heq
        apply hlast
        exact Fin.ext heq
      change (w.1 i).val ≤ (w.1 (Fin.last k)).val at hh
      omega
    let v : Inc j (k+1) := ⟨fun i => ⟨(w.1 i).val, hb i⟩,
      fun a b hab => w.2 hab⟩
    refine ⟨Sum.inl v, ?_⟩
    apply Subtype.ext
    funext i
    exact Fin.ext rfl

def wordsEquiv (j k : ℕ) : Inc j (k+1) ⊕ Inc j k ≃ Inc (j+1) (k+1) :=
  Equiv.ofBijective (joinWords j k) ⟨joinWords_injective j k,joinWords_surjective j k⟩

def wordProduct {R : Type*} [Monoid R] (F : ℕ → R) {j k : ℕ} (w : Inc j k) : R :=
  (List.ofFn fun i : Fin k => F (w.1 (Fin.rev i)).val).prod

def orderedSum {R : Type*} [AddCommMonoid R] [Monoid R] (F : ℕ → R) (j k : ℕ) : R :=
  ∑ w : Inc j k, wordProduct F w

theorem wordProduct_lift {R : Type*} [Monoid R] (F : ℕ → R) {j k : ℕ} (w : Inc j k) :
    wordProduct F (liftWord w) = wordProduct F w := rfl

theorem wordProduct_append {R : Type*} [Monoid R] (F : ℕ → R) {j k : ℕ} (w : Inc j k) :
    wordProduct F (appendWord w) = F j * wordProduct F w := by
  simp only [wordProduct, List.ofFn_succ, Fin.rev_zero, appendWord, Fin.snoc_last,
    Fin.val_last, List.prod_cons]
  congr 1
  congr 1
  congr 1
  funext i
  simp [Fin.rev_succ]

theorem orderedSum_step {R : Type*} [Semiring R]
    (F : ℕ → R) (j k : ℕ) :
    orderedSum F (j+1) (k+1) = orderedSum F j (k+1) + F j * orderedSum F j k := by
  have he := Fintype.sum_equiv (wordsEquiv j k)
    (fun w => wordProduct F (joinWords j k w)) (wordProduct F) (fun _ => rfl)
  unfold orderedSum
  rw [← he, Fintype.sum_sum_type]
  simp only [joinWords, Sum.elim_inl, Sum.elim_inr, wordProduct_lift, wordProduct_append,
    Finset.mul_sum]

theorem orderedSum_zero {R : Type*} [Semiring R] (F : ℕ → R) (j : ℕ) :
    orderedSum F j 0 = 1 := by
  let w : Inc j 0 := ⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩
  let : Unique (Inc j 0) := ⟨⟨w⟩, fun v => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  simp [orderedSum, wordProduct]

theorem orderedSum_empty {R : Type*} [Semiring R] (F : ℕ → R) (k : ℕ) :
    orderedSum F 0 (k+1) = 0 := by
  let : IsEmpty (Inc 0 (k+1)) := ⟨fun w => Fin.elim0 (w.1 0)⟩
  simp [orderedSum]

theorem riemann_eq_ordered {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M k : ℕ) :
    riemannDyson H t M k = orderedSum (fun j => H ((j : ℝ)*t/M)) M k := by
  classical
  unfold riemannDyson orderedSum wordProduct
  exact Finset.sum_subtype _ (by simp) _

def grid (t : ℝ) (M j : ℕ) : ℝ := (j : ℝ)*t/M

def coefficient {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M j k : ℕ) : Mat N :=
  ((t/M : ℝ)^k) • orderedSum (fun r => H (grid t M r)) j k

theorem coefficient_zero {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M j : ℕ) :
    coefficient H t M j 0 = 1 := by simp [coefficient, orderedSum_zero]

theorem coefficient_initial {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M k : ℕ) :
    coefficient H t M 0 (k+1) = 0 := by simp [coefficient, orderedSum_empty]

theorem coefficient_step {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M j k : ℕ) :
    coefficient H t M (j+1) (k+1) = coefficient H t M j (k+1) +
      (t/M : ℝ) • (H (grid t M j) * coefficient H t M j k) := by
  simp only [coefficient, orderedSum_step, smul_add, mul_smul_comm, smul_smul, ← pow_succ']

theorem coefficient_matches {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M k : ℕ) :
    (-Complex.I*(t : ℂ)/(M : ℂ))^k • riemannDyson H t M k =
      (-Complex.I)^k • coefficient H t M M k := by
  rw [coefficient]
  simp only [grid]
  rw [← riemann_eq_ordered]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_natCast, mul_pow, div_pow]
  ring

theorem error_dominated {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (M K : ℕ) :
    ‖∑ k ∈ Finset.range (K+1), (-Complex.I)^k • dysonTerm H k t -
      ∑ k ∈ Finset.range (K+1), (-Complex.I*(t : ℂ)/(M : ℂ))^k • riemannDyson H t M k‖ ≤
      ∑ k ∈ Finset.range (K+1), ‖dysonTerm H k t-coefficient H t M M k‖ := by
  simp_rw [coefficient_matches]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (K+1), ‖(-Complex.I)^k • dysonTerm H k t -
      (-Complex.I)^k • coefficient H t M M k‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← smul_sub, norm_smul]
      simp [norm_pow]

end InteractionPictureSim.DiscretizationProof

namespace InteractionPictureSim.DiscretizationProof
open InteractionPictureSim.DysonProof
open MeasureTheory Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
variable {N : ℕ}

theorem grid_add (t : ℝ) (M j : ℕ) : grid t M (j+1) = grid t M j+t/M := by
  simp only [grid, Nat.cast_add, Nat.cast_one]
  ring

theorem grid_step (t : ℝ) (M j : ℕ) : grid t M (j+1)-grid t M j=t/M := by
  rw [grid_add]
  ring

theorem grid_nonneg {t : ℝ} (ht : 0 ≤ t) (M j : ℕ) : 0 ≤ grid t M j := by
  unfold grid
  positivity

theorem grid_end (t : ℝ) {M : ℕ} (hM : 0 < M) : grid t M M=t := by
  unfold grid
  have hm : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  field_simp

theorem grid_mem {t : ℝ} (ht : 0 ≤ t) {M j : ℕ} (hM : 0 < M) (hj : j ≤ M) :
    grid t M j ∈ Icc 0 t := by
  refine ⟨grid_nonneg ht M j, ?_⟩
  unfold grid
  apply (div_le_iff₀ (show (0 : ℝ) < M by exact_mod_cast hM)).mpr
  have hh := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ M by exact_mod_cast hj) ht
  nlinarith

def totalError (H : ℝ → Mat N) (t : ℝ) (M K j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (K+1), ‖dysonTerm H k (grid t M j)-coefficient H t M j k‖

theorem totalError_nonneg (H : ℝ → Mat N) (t : ℝ) (M K j : ℕ) :
    0 ≤ totalError H t M K j := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem totalError_initial (H : ℝ → Mat N) (t : ℝ) (M K : ℕ) :
    totalError H t M K 0=0 := by
  apply Finset.sum_eq_zero
  intro k _
  cases k with
  | zero => simp [dysonTerm, coefficient_zero]
  | succ k => simp [grid, dysonTerm, coefficient_initial]

theorem totalError_shift (H : ℝ → Mat N) (t : ℝ) (M K j : ℕ) :
    totalError H t M K j =
      ∑ k ∈ Finset.range K, ‖dysonTerm H (k+1) (grid t M j)-coefficient H t M j (k+1)‖ := by
  simp only [totalError, Finset.sum_range_succ', coefficient_zero, dysonTerm,
    sub_self, norm_zero, add_zero]

theorem coefficient_error_step (H : ℝ → Mat N) (t : ℝ) (M j k : ℕ) :
    dysonTerm H (k+1) (grid t M (j+1))-coefficient H t M (j+1) (k+1) =
      (dysonTerm H (k+1) (grid t M j)-coefficient H t M j (k+1))+
      (t/M : ℝ) • (H (grid t M j)*(dysonTerm H k (grid t M j)-coefficient H t M j k))+
      localDefect H k (grid t M j) (grid t M (j+1)) := by
  rw [coefficient_step, localDefect, grid_step]
  simp only [mul_sub, smul_sub]
  abel

theorem totalError_step {H : ℝ → Mat N} {t : ℝ} (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Icc 0 t))
    (hi : IntervalIntegrable (speed H t) volume 0 t) (M K j : ℕ)
    (hM : 0 < M) (hj : j+1 ≤ M) :
    totalError H t M K (j+1) ≤ (1+maxNorm H t*(t/M))*totalError H t M K j+
      Real.exp (maxNorm H t*grid t M (j+1))*
        ((t/M)*(∫ r in grid t M j..grid t M (j+1), speed H t r)+
          maxNorm H t^2*(t/M)^2/2) := by
  let A := maxNorm H t
  let delta := t/M
  let a := grid t M j
  let b := grid t M (j+1)
  have hA : 0 ≤ A := max_nonneg ht.le hH.continuousOn
  have hd : 0 ≤ delta := by dsimp [delta]; positivity
  have ha : a ∈ Icc 0 t := grid_mem ht.le hM (by omega)
  have hb : b ∈ Icc 0 t := grid_mem ht.le hM hj
  have hab : a ≤ b := by dsimp [a,b]; rw [grid_add]; linarith
  have hpoint (k : ℕ) : ‖dysonTerm H (k+1) b-coefficient H t M (j+1) (k+1)‖ ≤
      ‖dysonTerm H (k+1) a-coefficient H t M j (k+1)‖+
      (delta*A)*‖dysonTerm H k a-coefficient H t M j k‖+‖localDefect H k a b‖ := by
    rw [show dysonTerm H (k+1) b-coefficient H t M (j+1) (k+1) = _ from
      coefficient_error_step H t M j k]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
    apply add_le_add_right
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    calc
      _ ≤ delta*(A*‖dysonTerm H k a-coefficient H t M j k‖) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (norm_le_max ht.le hH.continuousOn ha) (norm_nonneg _))) hd
      _ = _ := by ring
  have hprefix : (∑ k ∈ Finset.range K, ‖dysonTerm H k a-coefficient H t M j k‖) ≤
      totalError H t M K j := by
    unfold totalError
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hdef := localDefect_sum_bound ht hH hi K ha.1 hab hb.2
  simp only [show b-a=delta from grid_step t M j] at hdef
  calc
    _ = ∑ k ∈ Finset.range K, ‖dysonTerm H (k+1) b-coefficient H t M (j+1) (k+1)‖ :=
      totalError_shift H t M K (j+1)
    _ ≤ ∑ k ∈ Finset.range K, (‖dysonTerm H (k+1) a-coefficient H t M j (k+1)‖+
        (delta*A)*‖dysonTerm H k a-coefficient H t M j k‖+‖localDefect H k a b‖) :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = totalError H t M K j+(delta*A)*
        (∑ k ∈ Finset.range K, ‖dysonTerm H k a-coefficient H t M j k‖)+
        (∑ k ∈ Finset.range K, ‖localDefect H k a b‖) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← totalError_shift H t M K j]
    _ ≤ totalError H t M K j+(delta*A)*totalError H t M K j+
        Real.exp (A*b)*(delta*(∫ r in a..b, speed H t r)+A^2*delta^2/2) :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hprefix (mul_nonneg hd hA)) _) hdef
    _ = _ := by ring

theorem totalError_bound {H : ℝ → Mat N} {t : ℝ} (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Icc 0 t))
    (hi : IntervalIntegrable (speed H t) volume 0 t) (M K : ℕ) (hM : 0 < M) :
    ∀ j ≤ M, totalError H t M K j ≤ Real.exp (maxNorm H t*grid t M j)*
      ((t/M)*(∫ r in 0..grid t M j, speed H t r)+maxNorm H t^2*(j : ℝ)*(t/M)^2/2) := by
  let A := maxNorm H t
  let delta := t/M
  have hA : 0 ≤ A := max_nonneg ht.le hH.continuousOn
  have hd : 0 ≤ delta := by dsimp [delta]; positivity
  intro j
  induction j with
  | zero =>
    intro _
    simp [totalError_initial, grid]
  | succ j ih =>
    intro hj
    have hj0 : j ≤ M := by omega
    have ha := grid_mem ht.le hM hj0
    have hb := grid_mem ht.le hM hj
    have hab : grid t M j ≤ grid t M (j+1) := by rw [grid_add]; linarith
    have hrec := totalError_step ht hH hi M K j hM hj
    have hexp : 1+A*delta ≤ Real.exp (A*delta) := by
      linarith [Real.add_one_le_exp (A*delta)]
    have hi0a := speed_integrable ht.le hi le_rfl ha.1 ha.2
    have hiab := speed_integrable ht.le hi ha.1 hab hb.2
    have heint := intervalIntegral.integral_add_adjacent_intervals hi0a hiab
    calc
      _ ≤ (1+A*delta)*totalError H t M K j+
          Real.exp (A*grid t M (j+1))*(delta*(∫ r in grid t M j..grid t M (j+1), speed H t r)+
            A^2*delta^2/2) := hrec
      _ ≤ Real.exp (A*delta)*totalError H t M K j+
          Real.exp (A*grid t M (j+1))*(delta*(∫ r in grid t M j..grid t M (j+1), speed H t r)+
            A^2*delta^2/2) := add_le_add_left
          (mul_le_mul_of_nonneg_right hexp (totalError_nonneg H t M K j)) _
      _ ≤ Real.exp (A*delta)*(Real.exp (A*grid t M j)*
            (delta*(∫ r in 0..grid t M j, speed H t r)+A^2*(j : ℝ)*delta^2/2))+
          Real.exp (A*grid t M (j+1))*(delta*(∫ r in grid t M j..grid t M (j+1), speed H t r)+
            A^2*delta^2/2) := add_le_add_left
          (mul_le_mul_of_nonneg_left (ih hj0) (Real.exp_pos _).le) _
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : A*delta+A*grid t M j=A*grid t M (j+1) := by
          rw [grid_add]
          dsimp [delta]
          ring
        rw [harg, ← heint]
        push_cast
        ring

theorem accumulated_error {H : ℝ → Mat N} {t : ℝ} (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Icc 0 t))
    (hi : IntervalIntegrable (speed H t) volume 0 t) (M K : ℕ) (hM : 0 < M) :
    ‖∑ k ∈ Finset.range (K+1), (-Complex.I)^k • dysonTerm H k t -
      ∑ k ∈ Finset.range (K+1), (-Complex.I*(t : ℂ)/(M : ℂ))^k • riemannDyson H t M k‖ ≤
      (t^2*Real.exp (maxNorm H t*t)*(avgRate H t+maxNorm H t^2))/(M : ℝ) := by
  have hsum := totalError_bound ht hH hi M K hM M le_rfl
  rw [grid_end t hM] at hsum
  have he : ‖∑ k ∈ Finset.range (K+1), (-Complex.I)^k • dysonTerm H k t -
      ∑ k ∈ Finset.range (K+1), (-Complex.I*(t : ℂ)/(M : ℂ))^k • riemannDyson H t M k‖ ≤
      totalError H t M K M := by
    simpa only [totalError, grid_end t hM] using error_dominated H t M K
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hc : 0 ≤ maxNorm H t^2*(M : ℝ)*(t/M)^2 := by positivity
  calc
    _ ≤ Real.exp (maxNorm H t*t)*((t/M)*(∫ r in 0..t, speed H t r)+
          maxNorm H t^2*(M : ℝ)*(t/M)^2/2) := he.trans hsum
    _ ≤ Real.exp (maxNorm H t*t)*((t/M)*(∫ r in 0..t, speed H t r)+
          maxNorm H t^2*(M : ℝ)*(t/M)^2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    _ = _ := by
      dsimp [avgRate, speed]
      field_simp

end InteractionPictureSim.DiscretizationProof

open InteractionPictureSim

/-- **Lemma 12** (Appendix A, p. 18). Let `H : ℝ → ℂ^{N×N}` be differentiable on `[0, t]`,
`t > 0`, with `‖Ḣ‖` integrable on `[0, t]`, and `⟨‖Ḣ‖⟩ = (1/t) ∫_0^t ‖dH(s)/ds‖ ds`. For every
integer `K ≥ 0`, every `ε₂ > 0` and every `M` with
`M ≥ (t²/ε₂) · 4 e^{max_s ‖H(s)‖ t} (⟨‖Ḣ‖⟩ + max_s ‖H(s)‖²)` and `M ≥ K²`,
`‖Σ_{k=0}^K (−i)^k D_k − Σ_{k=0}^K (−i t/M)^k B_k‖ ≤ ε₂` in spectral norm, where `D_k` is the Dyson
term and `B_k = Σ_{0 ≤ m_1 < ⋯ < m_k < M} H(m_k t/M) ⋯ H(m_1 t/M)`. -/
theorem solution {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (ht : 0 < t)
    (hH : DifferentiableOn ℝ H (Set.Icc 0 t))
    (hHdot : IntervalIntegrable (fun s => ‖derivWithin H (Set.Icc 0 t) s‖) MeasureTheory.volume 0 t)
    (K : ℕ) (ε₂ : ℝ) (hε₂ : 0 < ε₂) (M : ℕ)
    (hM₁ : t ^ 2 / ε₂ * 4 * Real.exp (maxNorm H t * t) * (avgRate H t + maxNorm H t ^ 2) ≤ M)
    (hM₂ : (K : ℝ) ^ 2 ≤ M) :
    ‖∑ k ∈ Finset.range (K + 1), (-Complex.I) ^ k • dysonTerm H k t -
        ∑ k ∈ Finset.range (K + 1), (-Complex.I * (t : ℂ) / (M : ℂ)) ^ k • riemannDyson H t M k‖
      ≤ ε₂ := by
  by_cases hK : K=0
  · subst K
    apply (DiscretizationProof.error_dominated H t M 0).trans
    simpa only [Nat.zero_add, Finset.sum_range_one, dysonTerm, DiscretizationProof.coefficient_zero,
      sub_self, norm_zero] using hε₂.le
  · have hkR : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hK)
    have hmR : (0 : ℝ) < M := by
      nlinarith only [hM₂,hkR,sq_nonneg ((K : ℝ)-1)]
    have hm : 0 < M := by exact_mod_cast hmR
    have hi : IntervalIntegrable (DiscretizationProof.speed H t) MeasureTheory.volume 0 t := hHdot
    have hRate : 0 ≤ avgRate H t := by
      unfold avgRate
      exact mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg_of_forall ht.le (fun _ => norm_nonneg _))
    let Q := t^2*Real.exp (maxNorm H t*t)*(avgRate H t+maxNorm H t^2)
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hMQ : 4*Q ≤ (M : ℝ)*ε₂ := by
      have heq : t^2/ε₂*4*Real.exp (maxNorm H t*t)*(avgRate H t+maxNorm H t^2) = (4*Q)/ε₂ := by
        dsimp [Q]
        ring
      have hh := hM₁
      rw [heq] at hh
      exact (div_le_iff₀ hε₂).mp hh
    have hbound : Q/(M : ℝ) ≤ ε₂ := by
      apply (div_le_iff₀ hmR).mpr
      nlinarith only [hMQ,hQ]
    exact (DiscretizationProof.accumulated_error ht hH hi M K hm).trans hbound

