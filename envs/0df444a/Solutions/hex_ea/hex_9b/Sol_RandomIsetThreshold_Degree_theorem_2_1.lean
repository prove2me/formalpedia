-- Prove2me | solution 1 for RandomIsetThreshold.Degree.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:11.230875+00:00
-- url     : https://prove2.me/submissions/d6bf76b6-0ed9-45ad-b297-f720d4587d53

import Mathlib
import Definitions.hex_fa.hex_0d.Def_RandomIsetThreshold_Degree_SelectorFourier
import Theorems.hex_54.hex_fb.Thm_RandomIsetThreshold_Degree_projection_bounds
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree.SELAux
open RandomIsetThreshold.Degree
theorem digits_unique (b : ℕ) (hb : 0 < b) : ∀ (m : ℕ) (d d' : ℕ → ℕ),
    (∀ i < m, d i < b) → (∀ i < m, d' i < b) →
    ∑ i ∈ Finset.range m, d i * b ^ (m - 1 - i) = ∑ i ∈ Finset.range m, d' i * b ^ (m - 1 - i) →
    ∀ i < m, d i = d' i := by
  intro m
  induction m with
  | zero => intro d d' _ _ _ i hi; omega
  | succ m ih =>
    intro d d' hd hd' hs
    have key : ∀ e : ℕ → ℕ, ∑ i ∈ Finset.range (m + 1), e i * b ^ (m + 1 - 1 - i) =
        b * ∑ i ∈ Finset.range m, e i * b ^ (m - 1 - i) + e m := by
      intro e
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' : i < m := Finset.mem_range.mp hi
        have : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
        rw [this, pow_succ]; ring
      · simp
    rw [key d, key d'] at hs
    have hm : d m = d' m := by
      have h1 := congrArg (· % b) hs
      simp only [Nat.mul_add_mod] at h1
      rwa [Nat.mod_eq_of_lt (hd m (by omega)), Nat.mod_eq_of_lt (hd' m (by omega))] at h1
    have hS : ∑ i ∈ Finset.range m, d i * b ^ (m - 1 - i) =
        ∑ i ∈ Finset.range m, d' i * b ^ (m - 1 - i) := by
      rw [hm] at hs
      have := Nat.add_right_cancel hs
      exact Nat.eq_of_mul_eq_mul_left hb this
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact ih d d' (fun j hj => hd j (by omega)) (fun j hj => hd' j (by omega)) hS i h
    · subst h; exact hm
def lexDigit {n : ℕ} (I : Finset (Fin n)) (i : ℕ) : ℕ :=
  if i < I.card then ((I.sort (· ≤ ·)).map (fun v => v.val + 1)).getD i 0 else 0
theorem lexCode_eq {n : ℕ} (I : Finset (Fin n)) :
    lexCode I = ∑ i ∈ Finset.range n, lexDigit I i * (n + 1) ^ (n - 1 - i) := rfl
theorem lexDigit_of_lt {n : ℕ} (I : Finset (Fin n)) (i : ℕ) (hi : i < I.card) :
    lexDigit I i = ((I.sort (· ≤ ·))[i]'(by simpa using hi)).val + 1 := by
  unfold lexDigit
  rw [if_pos hi]
  have hl : i < ((I.sort (· ≤ ·)).map (fun v => v.val + 1)).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ hl, List.getElem_map]
theorem lexDigit_lt {n : ℕ} (I : Finset (Fin n)) (i : ℕ) : lexDigit I i < n + 1 := by
  by_cases hi : i < I.card
  · rw [lexDigit_of_lt I i hi]
    have := ((I.sort (· ≤ ·))[i]'(by simpa using hi)).isLt
    omega
  · unfold lexDigit; rw [if_neg hi]; omega
theorem lexCode_injective {n : ℕ} : Function.Injective (lexCode (n := n)) := by
  intro I J h
  rw [lexCode_eq, lexCode_eq] at h
  have hd := digits_unique (n + 1) (by omega) n (lexDigit I) (lexDigit J)
    (fun i _ => lexDigit_lt I i) (fun i _ => lexDigit_lt J i) h
  have hI := I.card_le_univ
  have hJ := J.card_le_univ
  simp only [Fintype.card_fin] at hI hJ
  have pos : ∀ (K : Finset (Fin n)) (i : ℕ), i < K.card → 0 < lexDigit K i := by
    intro K i hi; rw [lexDigit_of_lt K i hi]; omega
  have zero : ∀ (K : Finset (Fin n)) (i : ℕ), ¬ i < K.card → lexDigit K i = 0 := by
    intro K i hi; unfold lexDigit; rw [if_neg hi]
  have hcard : I.card = J.card := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hd I.card (by omega)
      rw [zero I I.card (lt_irrefl _)] at this
      have := pos J I.card hlt; omega
    · have := hd J.card (by omega)
      rw [zero J J.card (lt_irrefl _)] at this
      have := pos I J.card hlt; omega
  have hlist : I.sort (· ≤ ·) = J.sort (· ≤ ·) := by
    apply List.ext_getElem
    · simp [hcard]
    · intro i h1 h2
      have hi : i < I.card := by simpa using h1
      have := hd i (by omega)
      rw [lexDigit_of_lt I i hi, lexDigit_of_lt J i (by omega)] at this
      exact Fin.ext (by omega)
  have := congrArg List.toFinset hlist
  simpa [Finset.sort_toFinset] using this
theorem lexFirst_spec {n : ℕ} (P : Finset (Fin n) → Prop) (h : ∃ I, P I) :
    P (lexFirst P) ∧ ∀ J, P J → lexCode (lexFirst P) ≤ lexCode J := by
  classical
  unfold lexFirst
  dsimp only
  split_ifs with hne
  · obtain ⟨hmem, hcode⟩ := Classical.choose_spec
      (Finset.mem_image.mp (Finset.min'_mem _ (hne.image lexCode)))
    refine ⟨(Finset.mem_filter.mp hmem).2, fun J hJ => ?_⟩
    rw [hcode]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩))
  · exfalso
    obtain ⟨I, hI⟩ := h
    exact hne ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩⟩
theorem lexFirst_none {n : ℕ} (P : Finset (Fin n) → Prop) (h : ¬ ∃ I, P I) :
    lexFirst P = ∅ := by
  classical
  unfold lexFirst
  dsimp only
  split_ifs with hne
  · exfalso; obtain ⟨I, hI⟩ := hne
    exact h ⟨I, (Finset.mem_filter.mp hI).2⟩
  · rfl
theorem lexFirst_eq_of_imp {n : ℕ} (P P' : Finset (Fin n) → Prop) (himp : ∀ I, P' I → P I)
    (hP' : P' (lexFirst P)) (hex : ∃ I, P I) : lexFirst P' = lexFirst P := by
  have h1 := lexFirst_spec P hex
  have h2 := lexFirst_spec P' ⟨_, hP'⟩
  apply lexCode_injective
  apply le_antisymm (h2.2 _ hP') (h1.2 _ (himp _ h2.1))
end RandomIsetThreshold.Degree.SELAux
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree.SELAux
open RandomIsetThreshold.Degree
variable {n r : ℕ}
noncomputable def wt (p : unitInterval) (b : Bool) : ℝ≥0∞ := ENNReal.ofReal (if b then (p : ℝ) else 1 - p)
noncomputable def Wt (p : unitInterval) (G : Cube n r) : ℝ≥0∞ := ∏ e, wt p (G e)
theorem ber_singleton (p : unitInterval) (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false p {b} = wt p b := by
  cases b
  · simp only [ProbabilityTheory.bernoulliMeasure_def, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton false), wt]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [Set.indicator, Set.mem_singleton_iff, Bool.true_eq_false, if_false, smul_zero,
      zero_add, Bool.false_eq_true]
    rw [ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.ofReal]
    congr 1
    ext; simp [Real.toNNReal_of_nonneg (sub_nonneg.mpr p.2.2)]
  · simp only [ProbabilityTheory.bernoulliMeasure_def, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton true), wt]
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp only [Set.indicator, Set.mem_singleton_iff, Bool.false_eq_true, if_false, smul_zero,
      add_zero, if_true]
    rw [ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.ofReal]
    congr 1
    ext; simp [Real.toNNReal_of_nonneg p.2.1]
theorem lintegral_graphLaw (p : unitInterval) (φ : Cube n r → ℝ≥0∞) :
    ∫⁻ G, φ G ∂(graphLaw n r p) = ∑ G, Wt p G * φ G := by
  rw [lintegral_fintype]
  apply Finset.sum_congr rfl
  intro G _
  rw [mul_comm]
  congr 1
  unfold graphLaw
  rw [Measure.pi_singleton]
  simp [ber_singleton, Wt]
theorem sum_Wt (p : unitInterval) : ∑ G : Cube n r, Wt p G = 1 := by
  have := lintegral_graphLaw (n := n) (r := r) p (fun _ => 1)
  simp only [mul_one, lintegral_const, measure_univ] at this
  rw [← this]
theorem lintegral_eval (p : unitInterval) (e : Edge n r) (F : Bool → ℝ≥0∞) :
    ∫⁻ H, F (H e) ∂(graphLaw n r p) = ∑ b, wt p b * F b := by
  have hmp := measurePreserving_eval
    (fun _ : Edge n r => ProbabilityTheory.bernoulliMeasure true false p) e
  unfold graphLaw
  rw [hmp.lintegral_comp (Measurable.of_discrete), lintegral_fintype]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm, ber_singleton]
theorem Wt_update (p : unitInterval) (G : Cube n r) (e : Edge n r) (b : Bool) :
    Wt p (Function.update G e b) * wt p (G e) = Wt p G * wt p b := by
  classical
  unfold Wt
  rw [Fintype.prod_eq_mul_prod_compl e, Fintype.prod_eq_mul_prod_compl e (fun i => wt p (G i))]
  simp only [Function.update_self]
  have : ∏ i ∈ ({e} : Finset (Edge n r))ᶜ, wt p (Function.update G e b i) =
      ∏ i ∈ ({e} : Finset (Edge n r))ᶜ, wt p (G i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have : i ≠ e := by simpa using hi
    rw [Function.update_of_ne this]
  rw [this]; ring
theorem involution_sum (p : unitInterval) (e : Edge n r) (Φ : Cube n r → Bool → ℝ≥0∞) :
    ∑ G, ∑ b, Wt p G * wt p b * Φ G b =
      ∑ G, ∑ b, Wt p G * wt p b * Φ (Function.update G e b) (G e) := by
  classical
  let σ : Cube n r × Bool → Cube n r × Bool := fun x => (Function.update x.1 e x.2, x.1 e)
  have hinv : Function.Involutive σ := by
    intro x
    simp only [σ, Function.update_self, Function.update_idem, Function.update_eq_self]
  let F : Cube n r × Bool → ℝ≥0∞ := fun x => Wt p x.1 * wt p x.2 * Φ x.1 x.2
  have h1 : ∑ G, ∑ b, Wt p G * wt p b * Φ G b = ∑ x, F x := by
    rw [Fintype.sum_prod_type]
  have h2 : ∑ G, ∑ b, Wt p G * wt p b * Φ (Function.update G e b) (G e) = ∑ x, F (σ x) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro G _
    apply Finset.sum_congr rfl; intro b _
    simp only [F, σ]
    rw [Wt_update]
  rw [h1, h2]
  exact (Equiv.sum_comp hinv.toPerm F).symm
theorem indep_subset {G : Cube n r} {I J : Finset (Fin n)} (h : Independent G I) (hJ : J ⊆ I) :
    Independent G J := fun e he hsub => h e he (hsub.trans hJ)
theorem lexIndependent_spec (k : ℕ) (G : Cube n r)
    (h : ∃ I : Finset (Fin n), I.card = k ∧ Independent G I) :
    (lexIndependent k G).card = k ∧ Independent G (lexIndependent k G) :=
  (lexFirst_spec _ h).1
theorem lexIndependent_card_le (k : ℕ) (G : Cube n r) : (lexIndependent k G).card ≤ k := by
  by_cases h : ∃ I : Finset (Fin n), I.card = k ∧ Independent G I
  · exact (lexIndependent_spec k G h).1.le
  · unfold lexIndependent; rw [lexFirst_none _ h]; simp
theorem add_edge (k : ℕ) (G : Cube n r) (e : Edge n r) (hGe : G e = false)
    (hne : ¬ e.val ⊆ lexIndependent k G) :
    lexIndependent k (Function.update G e true) = lexIndependent k G := by
  classical
  have himp : ∀ I : Finset (Fin n), (I.card = k ∧ Independent (Function.update G e true) I) →
      (I.card = k ∧ Independent G I) := by
    rintro I ⟨hc, hI⟩
    refine ⟨hc, fun e' he' => hI e' ?_⟩
    by_cases h : e' = e
    · subst h; simp
    · rw [Function.update_of_ne h]; exact he'
  by_cases hex : ∃ I : Finset (Fin n), I.card = k ∧ Independent G I
  · unfold lexIndependent
    apply lexFirst_eq_of_imp _ _ himp _ hex
    obtain ⟨hc, hI⟩ := lexIndependent_spec k G hex
    refine ⟨hc, fun e' he' => ?_⟩
    by_cases h : e' = e
    · subst h; exact hne
    · rw [Function.update_of_ne h] at he'; exact hI e' he'
  · unfold lexIndependent
    rw [lexFirst_none _ hex, lexFirst_none]
    rintro ⟨I, hI⟩; exact hex ⟨I, himp I hI⟩
theorem change_cases (k : ℕ) (G : Cube n r) (e : Edge n r) (b : Bool)
    (hch : lexIndependent k (Function.update G e b) ≠ lexIndependent k G) :
    (b = true ∧ e.val ⊆ lexIndependent k G) ∨
      (G e = true ∧ e.val ⊆ lexIndependent k (Function.update G e b)) := by
  cases b <;> cases hG : G e
  · exfalso; apply hch; rw [← hG, Function.update_eq_self]
  · right
    refine ⟨rfl, ?_⟩
    by_contra hsub
    set G' := Function.update G e false with hG'
    have hG'e : G' e = false := by simp [hG']
    have := add_edge k G' e hG'e hsub
    have hGG : Function.update G' e true = G := by
      rw [hG', Function.update_idem, ← hG, Function.update_eq_self]
    rw [hGG] at this
    exact hch this.symm
  · left
    refine ⟨rfl, ?_⟩
    by_contra hsub
    exact hch (add_edge k G e hG hsub)
  · exfalso; apply hch; rw [← hG, Function.update_eq_self]
theorem sqDist_indicator_le (I J : Finset (Fin n)) :
    sqDist (indicator I) (indicator J) ≤ (I.card + J.card : ℝ) := by
  classical
  unfold sqDist indicator
  have hI : (I.card : ℝ) = ∑ v, (if v ∈ I then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]; simp
  have hJ : (J.card : ℝ) = ∑ v, (if v ∈ J then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]; simp
  rw [hI, hJ, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  split_ifs <;> norm_num
theorem sqDist_self' (x : Vector n) : sqDist x x = 0 := by simp [sqDist]
theorem edge_count_le (I : Finset (Fin n)) (k : ℕ) (hI : I.card ≤ k) :
    ∑ e : Edge n r, (if e.val ⊆ I then (1 : ℝ≥0∞) else 0) ≤ (Nat.choose k r : ℝ≥0∞) := by
  classical
  rw [Finset.sum_boole]
  have h1 : (Finset.univ.filter (fun e : Edge n r => e.val ⊆ I)).card ≤
      (I.powersetCard r).card := by
    apply Finset.card_le_card_of_injOn (fun e => e.val)
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      exact Finset.mem_powersetCard.mpr ⟨he', e.2⟩
    · intro a _ b _ h; exact Subtype.ext h
  rw [Finset.card_powersetCard] at h1
  have h2 := Nat.choose_le_choose r hI
  exact_mod_cast h1.trans h2
end RandomIsetThreshold.Degree.SELAux
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree.SELAux
open RandomIsetThreshold.Degree
variable {n r : ℕ}
theorem pointwise_bound (k : ℕ) (G : Cube n r) (e : Edge n r) (b : Bool) :
    ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e b))) ≤
      2 * k * ((if b = true ∧ e.val ⊆ lexIndependent k G then 1 else 0) +
        (if G e = true ∧ e.val ⊆ lexIndependent k (Function.update G e b) then 1 else 0)) := by
  classical
  by_cases hch : lexIndependent k (Function.update G e b) = lexIndependent k G
  · unfold selector; rw [hch, sqDist_self']; simp
  · have hle : sqDist (selector k G) (selector k (Function.update G e b)) ≤ 2 * k := by
      unfold selector
      refine (sqDist_indicator_le _ _).trans ?_
      have h1 := lexIndependent_card_le k G
      have h2 := lexIndependent_card_le k (Function.update G e b)
      have : ((lexIndependent k G).card : ℝ) + (lexIndependent k (Function.update G e b)).card ≤
          k + k := by exact_mod_cast Nat.add_le_add h1 h2
      linarith
    have hone : (1 : ℝ≥0∞) ≤ ((if b = true ∧ e.val ⊆ lexIndependent k G then 1 else 0) +
        (if G e = true ∧ e.val ⊆ lexIndependent k (Function.update G e b) then 1 else 0)) := by
      rcases change_cases k G e b hch with h | h
      · rw [if_pos h]; exact le_self_add
      · rw [if_pos h]; exact le_add_self
    calc ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e b)))
        ≤ ENNReal.ofReal (2 * k) := ENNReal.ofReal_le_ofReal hle
      _ = 2 * k * 1 := by rw [mul_one, ENNReal.ofReal_mul (by norm_num)]; simp
      _ ≤ _ := by gcongr
theorem edge_term (p : unitInterval) (k : ℕ) (e : Edge n r) :
    ∫⁻ G, ∫⁻ H, ∫⁻ (s : Unit),
        ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e (H e))))
          ∂(Measure.dirac ()) ∂(graphLaw n r p) ∂(graphLaw n r p) ≤
      2 * k * (2 * (wt p true *
        ∑ G : Cube n r, Wt p G * (if e.val ⊆ lexIndependent k G then 1 else 0))) := by
  classical
  have hd : ∀ c : ℝ≥0∞, ∫⁻ (_ : Unit), c ∂(Measure.dirac ()) = c := by
    intro c; rw [lintegral_const, measure_univ, mul_one]
  have e1 : ∀ G : Cube n r, ∫⁻ H, ∫⁻ (_ : Unit), ENNReal.ofReal (sqDist (selector k G)
      (selector k (Function.update G e (H e)))) ∂(Measure.dirac ()) ∂(graphLaw n r p) =
      ∫⁻ H, ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e (H e))))
        ∂(graphLaw n r p) := by
    intro G; apply lintegral_congr; intro H; exact hd _
  rw [lintegral_congr e1]
  rw [lintegral_graphLaw]
  have e2 : ∀ G : Cube n r, ∫⁻ H, ENNReal.ofReal (sqDist (selector k G)
      (selector k (Function.update G e (H e)))) ∂(graphLaw n r p) =
      ∑ b, wt p b * ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e b))) :=
    fun G => lintegral_eval p e
      (fun b => ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e b))))
  simp only [e2]
  set A : Cube n r → Bool → ℝ≥0∞ :=
    fun G b => if b = true ∧ e.val ⊆ lexIndependent k G then 1 else 0 with hA
  set B : Cube n r → Bool → ℝ≥0∞ :=
    fun G b => if G e = true ∧ e.val ⊆ lexIndependent k (Function.update G e b) then 1 else 0
    with hB
  have step1 : ∑ G, Wt p G * ∑ b, wt p b *
        ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e b))) ≤
      ∑ G, ∑ b, Wt p G * wt p b * (2 * k * (A G b + B G b)) := by
    apply Finset.sum_le_sum; intro G _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    rw [mul_assoc]
    gcongr
    exact pointwise_bound k G e b
  have hBA : ∀ G b, B (Function.update G e b) (G e) = A G b := by
    intro G b
    simp only [hA, hB, Function.update_self, Function.update_idem, Function.update_eq_self]
  have step2 : ∑ G, ∑ b, Wt p G * wt p b * (2 * k * (A G b + B G b)) =
      2 * k * (∑ G, ∑ b, Wt p G * wt p b * A G b + ∑ G, ∑ b, Wt p G * wt p b * B G b) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro G _
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    ring
  have step3 : ∑ G, ∑ b, Wt p G * wt p b * B G b = ∑ G, ∑ b, Wt p G * wt p b * A G b := by
    rw [involution_sum p e B]
    simp only [hBA]
  have step4 : ∑ G, ∑ b, Wt p G * wt p b * A G b =
      wt p true * ∑ G : Cube n r, Wt p G * (if e.val ⊆ lexIndependent k G then 1 else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro G _
    simp only [hA, Fintype.sum_bool]
    simp
    ring_nf
  calc _ ≤ _ := step1
    _ = _ := by rw [step2, step3, step4, two_mul (wt p true * _)]
theorem influence_bound (p : unitInterval) (k : ℕ) :
    detInfluence p (selector (n := n) (r := r) k) ≤
      ENNReal.ofReal (2 * (p : ℝ) * k * Nat.choose k r) := by
  classical
  unfold detInfluence influence
  calc (1 / 2 : ℝ≥0∞) * ∑ e : Edge n r, ∫⁻ G, ∫⁻ H, ∫⁻ (s : Unit),
        ENNReal.ofReal (sqDist (selector k G) (selector k (Function.update G e (H e))))
          ∂(Measure.dirac ()) ∂(graphLaw n r p) ∂(graphLaw n r p)
      ≤ (1 / 2 : ℝ≥0∞) * ∑ e : Edge n r, 2 * k * (2 * (wt p true *
        ∑ G : Cube n r, Wt p G * (if e.val ⊆ lexIndependent k G then 1 else 0))) := by
        gcongr with e; exact edge_term p k e
    _ = (1 / 2 : ℝ≥0∞) * (2 * k * (2 * (wt p true *
        ∑ G : Cube n r, Wt p G * ∑ e : Edge n r,
          (if e.val ⊆ lexIndependent k G then 1 else 0)))) := by
        congr 1
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ (1 / 2 : ℝ≥0∞) * (2 * k * (2 * (wt p true *
        ∑ G : Cube n r, Wt p G * (Nat.choose k r : ℝ≥0∞)))) := by
        gcongr with G
        exact edge_count_le _ k (lexIndependent_card_le k G)
    _ = (1 / 2 : ℝ≥0∞) * (2 * k * (2 * (wt p true * (Nat.choose k r : ℝ≥0∞)))) := by
        rw [← Finset.sum_mul, sum_Wt, one_mul]
    _ = ENNReal.ofReal (2 * (p : ℝ) * k * Nat.choose k r) := by
        have hp0 : (0 : ℝ) ≤ p := p.2.1
        unfold wt
        simp only [if_true]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          ENNReal.ofReal_ofNat]
        have h2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
          rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
        calc (1 / 2 : ℝ≥0∞) * (2 * k * (2 * (ENNReal.ofReal p * (Nat.choose k r : ℝ≥0∞))))
            = ((1 / 2 : ℝ≥0∞) * 2) * (2 * ENNReal.ofReal p * k * (Nat.choose k r : ℝ≥0∞)) := by
              ring
          _ = _ := by rw [h2, one_mul]
theorem card_le_independenceNumber (G : Cube n r) (I : Finset (Fin n)) (hI : Independent G I) :
    I.card ≤ independenceNumber G := by
  classical
  unfold independenceNumber
  have hmem : I.card ∈ (Finset.univ.filter (Independent G)).image Finset.card :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  have hle := Finset.le_max hmem
  rw [hm] at hle ⊢
  exact WithBot.coe_le_coe.mp hle
theorem exists_indep_of_le (G : Cube n r) (k : ℕ) (hk : 1 ≤ k) (h : k ≤ independenceNumber G) :
    ∃ I : Finset (Fin n), I.card = k ∧ Independent G I := by
  classical
  unfold independenceNumber at h
  set s := (Finset.univ.filter (Independent G)).image Finset.card with hs
  rcases hmax : s.max with _ | m
  · rw [hmax] at h; simp at h; omega
  · rw [hmax] at h
    have hm : m ∈ s := Finset.mem_of_max hmax
    simp only [Option.getD_some] at h
    obtain ⟨J, hJ, hJc⟩ := Finset.mem_image.mp hm
    have hJi := (Finset.mem_filter.mp hJ).2
    obtain ⟨I, hIJ, hIc⟩ := Finset.exists_subset_card_eq (show k ≤ J.card by
      rw [hJc]; exact_mod_cast h)
    exact ⟨I, hIc, indep_subset hJi hIJ⟩
theorem exists_set_eq (k : ℕ) (hk : 1 ≤ k) :
    {G : Cube n r | ∃ I : Finset (Fin n),
      Independent G I ∧ I.card = k ∧ selector k G = indicator I} =
      {G | k ≤ independenceNumber G} := by
  ext G
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨I, hI, hc, _⟩
    rw [← hc]; exact card_le_independenceNumber G I hI
  · intro h
    obtain ⟨hc, hI⟩ := lexIndependent_spec k G (exists_indep_of_le G k hk h)
    exact ⟨_, hI, hc, rfl⟩
theorem sqNorm_indicator (I : Finset (Fin n)) : sqNorm (indicator I) = I.card := by
  classical
  unfold sqNorm indicator
  have : ∀ v : Fin n, (if v ∈ I then (1 : ℝ) else 0) ^ 2 = if v ∈ I then 1 else 0 := by
    intro v; split_ifs <;> norm_num
  simp_rw [this]
  rw [Finset.sum_boole]; simp
end RandomIsetThreshold.Degree.SELAux
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.SELAux
theorem solution
(n r k : ℕ) (hr : 2 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    (p : unitInterval) (hp : 0 < (p : ℝ) ∧ (p : ℝ) < 1) :
    let h := selector (r := r) k
    detInfluence p h ≤ ENNReal.ofReal (2 * (p : ℝ) * k * Nat.choose k r) ∧
    (graphLaw n r p).real {G | ∃ I : Finset (Fin n),
      Independent G I ∧ I.card = k ∧ h G = indicator I} =
      (graphLaw n r p).real {G | k ≤ independenceNumber G} ∧
    ∀ (D : ℕ) (γ : ℝ), 0 < γ →
      let f := fourierProjection p D h
      DegreeLE f (D : ℝ) ∧ detNormMoment p f ≤ (k : ℝ≥0∞) ∧
      (graphLaw n r p).real {G | ExactSize k γ G (f G)} ≥
        (graphLaw n r p).real {G | k ≤ independenceNumber G} -
          (detInfluence p h).toReal / (γ * k * ((D : ℝ) + 1)) := by
  intro h
  have hk1 : 1 ≤ k := by omega
  have hinf := influence_bound (n := n) (r := r) p k
  refine ⟨hinf, by rw [exists_set_eq k hk1], ?_⟩
  intro D γ hγ f
  obtain ⟨hdeg, hnorm, hproj⟩ := projection_bounds n r p hp h D
  refine ⟨hdeg, ?_, ?_⟩
  · refine hnorm.trans ?_
    unfold detNormMoment
    calc ∫⁻ G, ENNReal.ofReal (sqNorm (h G)) ∂(graphLaw n r p)
        ≤ ∫⁻ _, (k : ℝ≥0∞) ∂(graphLaw n r p) := by
          apply lintegral_mono; intro G
          show ENNReal.ofReal (sqNorm (indicator (lexIndependent k G))) ≤ _
          rw [sqNorm_indicator, ENNReal.ofReal_natCast]
          show ((lexIndependent k G).card : ℝ≥0∞) ≤ k
          exact_mod_cast lexIndependent_card_le k G
      _ = k := by simp
  · set μ := graphLaw n r p with hμ
    set A := {G : Cube n r | k ≤ independenceNumber G}
    set B := {G : Cube n r | γ * k < sqDist (f G) (h G)}
    have hsub : A \ B ⊆ {G | ExactSize k γ G (f G)} := by
      rintro G ⟨hA, hB⟩
      obtain ⟨hc, hI⟩ := lexIndependent_spec k G (exists_indep_of_le G k hk1 hA)
      refine ⟨lexIndependent k G, hI, hc, ?_⟩
      unfold Close
      rw [hc]
      simp only [B, Set.mem_ofPred_eq, not_lt] at hB
      exact hB
    have hAB : μ.real A ≤ μ.real (A \ B) + μ.real B := by
      calc μ.real A ≤ μ.real ((A \ B) ∪ B) := measureReal_mono (by
            intro x hx; by_cases hxB : x ∈ B
            · exact Or.inr hxB
            · exact Or.inl ⟨hx, hxB⟩)
        _ ≤ _ := measureReal_union_le _ _
    have hI_ne : detInfluence p h ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hinf
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hc0 : 0 < γ * k * ((D : ℝ) + 1) := by positivity
    have hmarkov : ENNReal.ofReal (γ * k) * μ B ≤
        ∫⁻ G, ENNReal.ofReal (sqDist (fourierProjection p D h G) (h G)) ∂μ := by
      calc ENNReal.ofReal (γ * k) * μ B
          ≤ ENNReal.ofReal (γ * k) * μ {G | ENNReal.ofReal (γ * k) ≤
              ENNReal.ofReal (sqDist (fourierProjection p D h G) (h G))} := by
            gcongr
            intro G hG
            simp only [B, Set.mem_ofPred_eq] at hG
            exact ENNReal.ofReal_le_ofReal hG.le
        _ ≤ _ := mul_meas_ge_le_lintegral₀ (Measurable.of_discrete).aemeasurable _
    have hB : μ.real B * (γ * k * ((D : ℝ) + 1)) ≤ (detInfluence p h).toReal := by
      have h0 : ((D : ℝ≥0∞) + 1) * (ENNReal.ofReal (γ * k) * μ B) ≤ ((D : ℝ≥0∞) + 1) *
          ∫⁻ G, ENNReal.ofReal (sqDist (fourierProjection p D h G) (h G)) ∂μ := by gcongr
      have h1 : ((D : ℝ≥0∞) + 1) * (ENNReal.ofReal (γ * k) * μ B) ≤ detInfluence p h :=
        h0.trans hproj
      have h2 := ENNReal.toReal_mono hI_ne h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
      have h3 : ((D : ℝ≥0∞) + 1).toReal = (D : ℝ) + 1 := by
        rw [ENNReal.toReal_add (by simp) (by simp)]; simp
      rw [h3] at h2
      rw [measureReal_def]
      nlinarith [h2]
    have hB' : μ.real B ≤ (detInfluence p h).toReal / (γ * k * ((D : ℝ) + 1)) := by
      rw [le_div_iff₀ hc0]; exact hB
    have := measureReal_mono (μ := μ) hsub
    show μ.real {G | ExactSize k γ G (f G)} ≥ μ.real A - _
    linarith
