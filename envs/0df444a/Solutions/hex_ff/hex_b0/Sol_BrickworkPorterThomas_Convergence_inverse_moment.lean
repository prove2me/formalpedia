-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.inverse_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:28:24.652131+00:00
-- url     : https://prove2.me/submissions/bf559a30-cbc2-4e85-ac59-06ab4316fb55

import Theorems.hex_bf.hex_81.Thm_BrickworkPorterThomas_Convergence_mass_ratio_iteration
import Theorems.hex_21.hex_c2.Thm_BrickworkPorterThomas_Convergence_F6_projector_lower_tail_order
import Theorems.hex_a3.hex_93.Thm_BrickworkPorterThomas_Convergence_depth_one_not_design
import Theorems.hex_27.hex_99.Thm_BrickworkPorterThomas_Convergence_inverse_moment_of_small_ball
import Theorems.hex_71.hex_0c.Thm_BrickworkPorterThomas_Convergence_marginalMass_eq_circuit
open MeasureTheory BrickworkPorterThomas.Convergence
open scoped ComplexConjugate
namespace BPT_F7
instance haar_prob (ι : Type) [Fintype ι] [DecidableEq ι] : IsProbabilityMeasure (haarSU ι) :=
  ⟨Measure.haarMeasure_self⟩
instance sc_qmat2 : SecondCountableTopology (Matrix (Bits 2) (Bits 2) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Bits 2 → Bits 2 → ℂ))
instance sc_su4 : SecondCountableTopology SU4 :=
  TopologicalSpace.Subtype.secondCountableTopology _
instance gateLaw_prob (M l : ℕ) : IsProbabilityMeasure (gateLaw M l) := by
  unfold gateLaw; infer_instance
def splitE {N k : ℕ} (e : Fin k ↪ Fin N) :
    Bits N ≃ Bits k × ({q // q ∉ Set.range e} → Fin 2) where
  toFun y := (y ∘ e, fun q => y q.1)
  invFun br q := if h : q ∈ Set.range e then br.1 (e.invOfMemRange ⟨q, h⟩) else br.2 ⟨q, h⟩
  left_inv y := by
    funext q
    by_cases h : q ∈ Set.range e
    · simp only [h, dite_true, Function.comp_apply, Function.Embedding.left_inv_of_invOfMemRange]
    · simp [h]
  right_inv br := by
    rcases br with ⟨b, r⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp
    · funext q
      simp [q.2]
lemma liftGate_eq {N : ℕ} (e : Fin 2 ↪ Fin N) (G : QMat 2) :
    liftGate e G = Matrix.reindex (splitE e).symm (splitE e).symm
      (Matrix.kroneckerMap (· * ·) G (1 : Matrix ({q // q ∉ Set.range e} → Fin 2)
        ({q // q ∉ Set.range e} → Fin 2) ℂ)) := by
  ext x y
  simp only [liftGate, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    Matrix.kroneckerMap_apply]
  have : (splitE e x).2 = (splitE e y).2 ↔ ∀ q, q ∉ Set.range e → x q = y q := by
    constructor
    · intro h q hq; exact congrFun h ⟨q, hq⟩
    · intro h; funext q; exact h q.1 q.2
  by_cases h : ∀ q, q ∉ Set.range e → x q = y q
  · rw [if_pos h, Matrix.one_apply, if_pos (this.2 h), mul_one]
    rfl
  · rw [if_neg h, Matrix.one_apply, if_neg (fun h' => h (this.1 h')), mul_zero]
lemma liftGate_mul {N : ℕ} (e : Fin 2 ↪ Fin N) (A B : QMat 2) :
    liftGate e A * liftGate e B = liftGate e (A * B) := by
  rw [liftGate_eq, liftGate_eq, liftGate_eq]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
lemma liftGate_one {N : ℕ} (e : Fin 2 ↪ Fin N) : liftGate e (1 : QMat 2) = 1 := by
  rw [liftGate_eq]
  simp only [Matrix.reindex_apply, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
lemma liftGate_conjTranspose {N : ℕ} (e : Fin 2 ↪ Fin N) (A : QMat 2) :
    Matrix.conjTranspose (liftGate e A) = liftGate e (Matrix.conjTranspose A) := by
  rw [liftGate_eq, liftGate_eq]
  simp only [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]
lemma liftGate_mem {N : ℕ} (e : Fin 2 ↪ Fin N) (A : QMat 2) (hA : A ∈ Matrix.unitaryGroup (Bits 2) ℂ) :
    liftGate e A ∈ Matrix.unitaryGroup (Bits N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose, liftGate_conjTranspose, liftGate_mul, ← Matrix.star_eq_conjTranspose,
    hA, liftGate_one]
lemma layerMat_mem (M j : ℕ) (h : Fin M → SU4) :
    layerMat M j h ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  unfold layerMat
  apply Submonoid.list_prod_mem
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨p, -, rfl⟩ := hA
  exact liftGate_mem _ _ (h p).2.1
lemma foldl_eq {α : Type} {R : Type} [Monoid R] (f : α → R) (L : List α) (A : R) :
    L.foldl (fun U j => f j * U) A = (L.reverse.map f).prod * A := by
  induction L generalizing A with
  | nil => simp
  | cons a L ih => simp [ih, mul_assoc]
lemma circuitMat_eq (M l : ℕ) (g : Gates M l) :
    circuitMat M l g = ((List.finRange l).reverse.map fun j => layerMat M j.val (g j)).prod := by
  unfold circuitMat
  rw [foldl_eq (fun j : Fin l => layerMat M j.val (g j)), mul_one]
lemma circuitMat_mem (M l : ℕ) (g : Gates M l) :
    circuitMat M l g ∈ Matrix.unitaryGroup (Bits (2 * M)) ℂ := by
  rw [circuitMat_eq]
  apply Submonoid.list_prod_mem
  intro A hA
  rw [List.mem_map] at hA
  obtain ⟨j, -, rfl⟩ := hA
  exact layerMat_mem _ _ _
lemma col_norm {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (j : ι) : ∑ y, ‖U y j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ y, ‖U y j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h]; push_cast
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Complex.conj_mul']; rfl
  exact_mod_cast h2
lemma liftGate_cont {N : ℕ} (e : Fin 2 ↪ Fin N) :
    Continuous fun G : QMat 2 => liftGate e G := by
  refine continuous_pi fun x => continuous_pi fun y => ?_
  unfold liftGate
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply _)
  · exact continuous_const
lemma layerMat_cont (M j : ℕ) : Continuous fun h : Fin M → SU4 => layerMat M j h := by
  unfold layerMat
  have := continuous_list_prod (X := Fin M → SU4) (M := QMat (2 * M)) (List.finRange M)
    (f := fun p (h : Fin M → SU4) => liftGate (ShallowShadows.ShadowNorm.brickPair M j p) (h p).val)
    (fun p _ => (liftGate_cont _).comp (continuous_subtype_val.comp (continuous_apply p)))
  exact this
lemma circuitMat_cont (M l : ℕ) : Continuous fun g : Gates M l => circuitMat M l g := by
  have : (fun g : Gates M l => circuitMat M l g) =
      fun g => (((List.finRange l).reverse).map fun j => layerMat M j.val (g j)).prod := by
    funext g; exact circuitMat_eq M l g
  rw [this]
  exact continuous_list_prod _ fun j _ => (layerMat_cont M j.val).comp (continuous_apply j)
lemma removeFinal_cont (M l : ℕ) (p : Fin M) :
    Continuous fun g : Gates M (l + 1) => removeFinal g p := by
  refine continuous_pi fun j => continuous_pi fun q => ?_
  unfold removeFinal
  split_ifs
  · exact continuous_const
  · exact (continuous_apply q).comp (continuous_apply j)
lemma marginalMass_cont {M l : ℕ} (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M)) :
    Continuous fun g : Gates M (l + 1) => marginalMass p S x g := by
  unfold marginalMass restCircuit
  refine continuous_finsetSum _ fun z _ => ?_
  exact (continuous_norm.comp ((continuous_apply _).comp ((continuous_apply _).comp
    ((circuitMat_cont M (l + 1)).comp (removeFinal_cont M l p))))).pow 2
lemma marginalMass_meas {M l : ℕ} (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M)) :
    Measurable fun g : Gates M (l + 1) => marginalMass p S x g :=
  (marginalMass_cont p S x).measurable
lemma marginalMass_nonneg {M l : ℕ} (p : Fin M) (S : Finset (Fin (2 * M))) (x : Bits (2 * M))
    (g : Gates M (l + 1)) : 0 ≤ marginalMass p S x g :=
  Finset.sum_nonneg fun _ _ => by positivity
lemma expandedInterval_card (M l : ℕ) (p i : Fin M) :
    (expandedInterval M l p i).card = 2 * (i.val + 1) := by
  classical
  set c := (ShallowShadows.ShadowNorm.brickPair M l p 0).val + 2 * M - 2 * i.val with hc
  have hM : 0 < 2 * M := by have := i.isLt; omega
  have hE : expandedInterval M l p i = (Finset.range (2 * (i.val + 1))).image
      (fun j => (⟨(c + j) % (2 * M), Nat.mod_lt _ hM⟩ : Fin (2 * M))) := by
    ext q
    simp only [expandedInterval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hq⟩; exact ⟨j, hj, Fin.ext (by rw [hq])⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  rw [hE, Finset.card_image_of_injOn, Finset.card_range]
  intro j1 hj1 j2 hj2 h
  simp only [Finset.coe_range, Set.mem_Iio] at hj1 hj2
  have h' : (c + j1) % (2 * M) = (c + j2) % (2 * M) := congrArg Fin.val h
  have h2 := Nat.ModEq.add_left_cancel' c h'
  have hi := i.isLt
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
lemma expandedInterval_last (M l : ℕ) (p i : Fin M) (hi : i.val + 1 = M) :
    expandedInterval M l p i = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [expandedInterval_card, Fintype.card_fin, hi]
lemma finalPair_card (M l : ℕ) (p : Fin M) : (finalPair M l p).card = 2 := by
  unfold finalPair; simp
lemma mass_univ (M l : ℕ) (p : Fin M) (x : Bits (2 * M)) (g : Gates M (l + 1)) :
    marginalMass p Finset.univ x g = 1 := by
  rw [marginalMass_eq_circuit M l p Finset.univ x (Finset.subset_univ _) g]
  rw [Finset.filter_true_of_mem (fun y _ q hq => absurd (Finset.mem_univ q) hq)]
  exact col_norm _ (circuitMat_mem M (l + 1) g) _
end BPT_F7
namespace BPT_F7
lemma split_event {M l : ℕ} (p i : Fin M) (x : Bits (2 * M)) (t d θ : ℝ) (ht : 0 < t) (hd : 0 < d)
    (hθ : 0 < θ) :
    {g : Gates M (l + 1) | finalGateMass p x g ≤ t / d} ⊆
      {g | marginalMass p (expandedInterval M l p i) x g < θ} ∪
      {g | ENNReal.ofReal ((θ / (t / d)) ^ (3 / 2 : ℝ)) ≤
        (ENNReal.ofReal (marginalMass p (expandedInterval M l p i) x g) /
          ENNReal.ofReal (finalGateMass p x g)) ^ (3 / 2 : ℝ)} := by
  intro g hg
  simp only [Set.mem_setOf_eq] at hg
  by_cases h1 : marginalMass p (expandedInterval M l p i) x g < θ
  · exact Or.inl h1
  right
  push_neg at h1
  simp only [Set.mem_setOf_eq]
  have hR0 : 0 ≤ finalGateMass p x g := marginalMass_nonneg _ _ _ _
  rcases hR0.lt_or_eq with hR | hR
  · rw [← ENNReal.ofReal_div_of_pos hR, ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (marginalMass_nonneg _ _ _ _) hR.le) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have htd : 0 < t / d := by positivity
    calc θ / (t / d) ≤ marginalMass p (expandedInterval M l p i) x g / (t / d) :=
          div_le_div_of_nonneg_right h1 htd.le
      _ ≤ marginalMass p (expandedInterval M l p i) x g / finalGateMass p x g :=
          div_le_div_of_nonneg_left (by linarith) hR hg
  · rw [← hR, ENNReal.ofReal_zero, ENNReal.div_zero (by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith),
      ENNReal.top_rpow_of_pos (by norm_num)]
    exact le_top
lemma tail_bound {M l : ℕ} (p i : Fin M) (x : Bits (2 * M)) (hM : 1 ≤ M) (hl : 1 ≤ l)
    (t d θ : ℝ) (ht : 0 < t) (hd : 0 < d) (hθ : 0 < θ) (B : ℝ) (hB : 0 < B)
    (hc : (64 : ℝ) ^ (i : ℕ) ≤ B * (θ / (t / d)) ^ (3 / 2 : ℝ)) :
    gateLaw M (l + 1) {g | finalGateMass p x g ≤ t / d} ≤
      gateLaw M (l + 1) {g | marginalMass p (expandedInterval M l p i) x g < θ} +
        ENNReal.ofReal B := by
  refine (measure_mono (split_event (l := l) p i x t d θ ht hd hθ)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  have hpos : 0 < (θ / (t / d)) ^ (3 / 2 : ℝ) := by positivity
  have hX : Measurable fun g : Gates M (l + 1) =>
      (ENNReal.ofReal (marginalMass p (expandedInterval M l p i) x g) /
          ENNReal.ofReal (finalGateMass p x g)) ^ (3 / 2 : ℝ) :=
    ((ENNReal.measurable_ofReal.comp (marginalMass_meas _ _ _)).div
      (ENNReal.measurable_ofReal.comp (marginalMass_meas _ _ _))).pow_const _
  refine (meas_ge_le_lintegral_div hX.aemeasurable (by simpa using hpos) ENNReal.ofReal_ne_top).trans ?_
  have hmr := mass_ratio_iteration M l p i x hM hl
  refine (ENNReal.div_le_div_right hmr _).trans ?_
  rw [ENNReal.div_le_iff (by simpa using hpos) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hB.le]
  rw [show (64 : ENNReal) ^ (i : ℕ) = ENNReal.ofReal ((64 : ℝ) ^ (i : ℕ)) by
    rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
  exact ENNReal.ofReal_le_ofReal hc
lemma rpow_three_halves_ge (w y : ℝ) (hw : 0 ≤ w) (hy : 0 ≤ y) (h : y ^ 2 ≤ w ^ 3) :
    y ≤ w ^ (3 / 2 : ℝ) := by
  have h2 : (w ^ (3 / 2 : ℝ)) ^ 2 = w ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw]; norm_num
  have h3 : 0 ≤ w ^ (3 / 2 : ℝ) := by positivity
  nlinarith [sq_nonneg (y - w ^ (3 / 2 : ℝ)), sq_nonneg (y + w ^ (3 / 2 : ℝ))]
lemma small_ball (M l k : ℕ) (p : Fin M) (x : Bits (2 * M)) (hM : 1 ≤ M) (hk : 8 ≤ k)
    (hdes : IsApproxDesign (circuitLaw M (l + 1)) k (designTol M k)) (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1) :
    gateLaw M (l + 1) {g | finalGateMass p x g ≤ t / (2 : ℝ) ^ (2 * M)} ≤
      ENNReal.ofReal (40323 * t ^ (12 / 11 : ℝ)) := by
  have hd : (0 : ℝ) < (2 : ℝ) ^ (2 * M) := by positivity
  rcases (show M = 1 ∨ 2 ≤ M by omega) with hM1 | hM2
  · 
    subst hM1
    have hS : finalPair 1 l p = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [finalPair_card]; rfl
    have : {g : Gates 1 (l + 1) | finalGateMass p x g ≤ t / (2 : ℝ) ^ (2 * 1)} = ∅ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      unfold finalGateMass; rw [hS, mass_univ]
      rw [div_lt_one (by norm_num)]; norm_num; linarith
    rw [this, measure_empty]; exact bot_le
  rcases Nat.eq_zero_or_pos l with hl0 | hl
  · subst hl0
    exact absurd hdes (depth_one_not_design M k hM2 (by omega))
  set u := t ^ (1 / 22 : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := Real.rpow_le_one ht.le ht1 (by norm_num)
  have htu : t = u ^ 22 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have ht12 : t ^ (12 / 11 : ℝ) = u ^ 24 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [ht12]
  have hd4 : (2 : ℝ) ^ (2 * M) = 4 ^ M := by rw [pow_mul]; norm_num
  by_cases hA : 1 ≤ (4 : ℝ) ^ (M - 1) * u ^ 6
  · 
    have hex : ∃ m : ℕ, 1 ≤ (4 : ℝ) ^ m * u ^ 6 := ⟨M - 1, hA⟩
    classical
    set m := Nat.find hex with hm
    have hm1 : 1 ≤ (4 : ℝ) ^ m * u ^ 6 := Nat.find_spec hex
    have hmle : m ≤ M - 1 := Nat.find_min' hex hA
    have hm4 : (4 : ℝ) ^ m * u ^ 6 ≤ 4 := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · rw [h0, pow_zero, one_mul]
        have : u ^ 6 ≤ 1 := pow_le_one₀ hu0.le hu1
        linarith
      · have hlt := Nat.find_min hex (show m - 1 < m by omega)
        push_neg at hlt
        have : (4 : ℝ) ^ m = 4 * 4 ^ (m - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [this]; nlinarith
    set i : Fin M := ⟨m, by omega⟩ with hi
    have hcard := expandedInterval_card M l p i
    set θ : ℝ := (2 : ℝ) ^ (expandedInterval M l p i).card / (2 * (2 : ℝ) ^ (2 * M)) with hθ
    have hθ0 : 0 < θ := by positivity
    have hF6 := F6_projector_lower_tail_order M l k 8 p i x hM (by norm_num) (by decide) hk hdes
    simp only at hF6
    have h4m : (2 : ℝ) ^ (expandedInterval M l p i).card = 4 * 4 ^ m := by
      rw [hcard, pow_mul]; norm_num; rw [pow_succ']
    have hw : θ / (t / (2 : ℝ) ^ (2 * M)) = 4 * 4 ^ m / (2 * u ^ 22) := by
      rw [hθ, h4m, ← htu]; field_simp
    have hc : (64 : ℝ) ^ (i : ℕ) ≤ (3 * u ^ 24) * (θ / (t / (2 : ℝ) ^ (2 * M))) ^ (3 / 2 : ℝ) := by
      rw [hw]
      have hy : (64 : ℝ) ^ m / (3 * u ^ 24) ≤ (4 * 4 ^ m / (2 * u ^ 22)) ^ (3 / 2 : ℝ) := by
        apply rpow_three_halves_ge _ _ (by positivity) (by positivity)
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have e64 : (64 : ℝ) ^ m = (4 ^ m) ^ 3 := by rw [← pow_mul, show (64:ℝ) = 4 ^ 3 by norm_num, ← pow_mul, mul_comm]
        rw [e64]
        set a := (4 : ℝ) ^ m
        have hv : a * u ^ 6 ≤ 4 := hm4
        have ha : 0 < a := by positivity
        have key : a ^ 3 * u ^ 18 ≤ 64 := by
          have := pow_le_pow_left₀ (by positivity) hv 3
          nlinarith [this]
        have hu66 : 0 < u ^ 66 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ a ^ 3 * u ^ 48 * 8 by positivity),
          pow_pos ha 3, pow_pos hu0 48]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < 3 * u ^ 24)).mp hy
      simpa [hi, mul_comm] using this
    refine (tail_bound p i x hM hl t _ θ ht hd hθ0 (3 * u ^ 24) (by positivity) hc).trans ?_
    refine (add_le_add hF6 le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [h4m]
    have h1 : (2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ) / (4 * 4 ^ m) ^ (8 / 2) ≤ 40320 * u ^ 24 := by
      rw [show (8 / 2 : ℕ) = 4 by norm_num, div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ ((4 : ℝ) ^ m * u ^ 6) ^ 4 := one_le_pow₀ hm1
      norm_num [Nat.factorial]
      nlinarith [this]
    linarith
  · push_neg at hA
    set i : Fin M := ⟨M - 1, by omega⟩ with hi
    have hSu : expandedInterval M l p i = Finset.univ := expandedInterval_last M l p i (by simp [hi]; omega)
    have hc : (64 : ℝ) ^ (i : ℕ) ≤ u ^ 24 * (1 / (t / (2 : ℝ) ^ (2 * M))) ^ (3 / 2 : ℝ) := by
      have hy : (64 : ℝ) ^ (M - 1) / u ^ 24 ≤ (1 / (t / (2 : ℝ) ^ (2 * M))) ^ (3 / 2 : ℝ) := by
        apply rpow_three_halves_ge _ _ (by positivity) (by positivity)
        rw [hd4, htu, one_div_div, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have e : (4 : ℝ) ^ M = 4 * 4 ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
        rw [e]
        have e64 : (64 : ℝ) ^ (M - 1) = (4 ^ (M - 1)) ^ 3 := by
          rw [show (64:ℝ) = 4 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
        rw [e64]
        set a := (4 : ℝ) ^ (M - 1)
        have ha : 0 < a := by positivity
        have key : a ^ 3 * u ^ 18 ≤ 1 := by
          have := pow_le_pow_left₀ (by positivity) hA.le 3
          nlinarith [this]
        nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ a ^ 3 * u ^ 48 by positivity),
          pow_pos ha 3, pow_pos hu0 48]
      have := (div_le_iff₀ (by positivity : (0:ℝ) < u ^ 24)).mp hy
      simpa [hi, mul_comm] using this
    refine (tail_bound p i x hM hl t _ 1 ht hd one_pos (u ^ 24) (by positivity) hc).trans ?_
    have : {g : Gates M (l + 1) | marginalMass p (expandedInterval M l p i) x g < 1} = ∅ := by
      ext g; simp [hSu, mass_univ]
    rw [this, measure_empty, zero_add]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [pow_pos hu0 24]
end BPT_F7
open BPT_F7 in
theorem solution : ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ K = 1 + 11 * A ∧
    ∀ (M l k : ℕ) (p : Fin M) (x : Bits (2 * M)), 1 ≤ M → 8 ≤ k →
      IsApproxDesign (circuitLaw M (l + 1)) k (designTol M k) →
      (∀ t : ℝ, 0 < t → t ≤ 1 →
        gateLaw M (l + 1) {g | finalGateMass p x g ≤ t / (2 : ℝ) ^ (2 * M)} ≤
          ENNReal.ofReal (A * t ^ (12 / 11 : ℝ))) ∧
      ∫⁻ g, (ENNReal.ofReal (finalGateMass p x g))⁻¹ ∂gateLaw M (l + 1) ≤
        ENNReal.ofReal (K * (2 : ℝ) ^ (2 * M)) := by
  refine ⟨40323, 1 + 11 * 40323, by norm_num, by norm_num, rfl, ?_⟩
  intro M l k p x hM hk hdes
  have hsb := small_ball M l k p x hM hk hdes
  refine ⟨hsb, ?_⟩
  exact inverse_moment_of_small_ball (gateLaw M (l + 1)) (fun g => finalGateMass p x g)
    (marginalMass_meas _ _ _) (fun g => marginalMass_nonneg _ _ _ g) _ 40323 (by positivity)
    (by norm_num) hsb
