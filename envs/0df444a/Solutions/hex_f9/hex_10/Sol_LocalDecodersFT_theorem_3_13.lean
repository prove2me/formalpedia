-- Prove2me | solution 1 for LocalDecodersFT.theorem_3_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:29:05.984796+00:00
-- url     : https://prove2.me/submissions/3a2d3c86-db0b-4e80-8eb6-93d74ccce4fe

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder
import Theorems.hex_3e.hex_74.Thm_LocalDecodersFT_corollary_3_12

set_option autoImplicit false

open LocalDecodersFT MeasureTheory
open scoped ENNReal

namespace T313

/-! ### The torus distance -/

lemma tdist_comm {D L : ℕ} (x y : Site D L) : tdist x y = tdist y x := by
  unfold tdist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]

lemma tdist_triangle {D L : ℕ} (x y z : Site D L) : tdist x z ≤ tdist x y + tdist y z := by
  unfold tdist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := ZMod.natAbs_valMinAbs_add_le (x i - y i) (y i - z i)
  rw [sub_add_sub_cancel] at h
  exact le_trans h (Int.natAbs_add_le _ _)

lemma qdist_comm {D L ne : ℕ} (a b : Qb D L ne) : qdist a b = qdist b a := tdist_comm _ _

lemma qdist_triangle {D L ne : ℕ} (a b c : Qb D L ne) : qdist a c ≤ qdist a b + qdist b c :=
  tdist_triangle _ _ _

/-- the number of qubits within distance `R` of a qubit -/
lemma ball_card {D L ne : ℕ} [NeZero L] (x : Qb D L ne) (R : ℕ) :
    (Finset.univ.filter fun u : Qb D L ne => qdist x u ≤ R).card ≤ ne * (2 * R + 1) ^ D := by
  classical
  let T : Finset ((Fin D → ℤ) × Fin ne) :=
    Fintype.piFinset (fun _ => Finset.Icc (-(R : ℤ)) R) ×ˢ Finset.univ
  have hT : T.card = (2 * R + 1) ^ D * ne := by
    simp only [T, Finset.card_product, Fintype.card_piFinset, Finset.card_univ, Fintype.card_fin,
      Int.card_Icc, Finset.prod_const]
    congr 2
    omega
  let f : Qb D L ne → (Fin D → ℤ) × Fin ne := fun u => (fun i => (u.1 i - x.1 i).valMinAbs, u.2)
  have hinj : Set.InjOn f ↑(Finset.univ.filter fun u : Qb D L ne => qdist x u ≤ R) := by
    intro u _ v _ huv
    simp only [f, Prod.mk.injEq] at huv
    obtain ⟨h1, h2⟩ := huv
    refine Prod.ext (funext fun i => ?_) h2
    have := congrFun h1 i
    have e := congrArg (fun z : ℤ => (z : ZMod L)) this
    simp only [ZMod.coe_valMinAbs] at e
    exact sub_left_inj.mp e
  have hmaps : Set.MapsTo f ↑(Finset.univ.filter fun u : Qb D L ne => qdist x u ≤ R) ↑T := by
    intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu
    simp only [T, f, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_Icc, Finset.coe_univ, Set.mem_univ, and_true]
    intro i
    have h1 : ((u.1 i - x.1 i).valMinAbs).natAbs ≤ qdist x u := by
      unfold qdist tdist
      rw [← ZMod.natAbs_valMinAbs_neg, neg_sub]
      exact Finset.single_le_sum (f := fun i => ((x.1 i - u.1 i).valMinAbs).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> omega
  have := Finset.card_le_card_of_injOn f hmaps hinj
  rw [hT] at this
  linarith [Nat.mul_comm ne ((2 * R + 1) ^ D)]

/-! ### An unclustered error has a partner at the next scale -/

section partner

variable {D L ne : ℕ} [NeZero L]

lemma diam_le {S : Finset (Qb D L ne)} {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ u ∈ S, ∀ v ∈ S, (qdist u v : ℝ) ≤ W) :
    (diam (fun a b : Qb D L ne => qdist a b) S : ℝ) ≤ W := by
  have : diam (fun a b : Qb D L ne => qdist a b) S ≤ ⌊W⌋₊ := by
    unfold diam
    apply Finset.sup_le
    intro u hu
    apply Finset.sup_le
    intro v hv
    exact Nat.le_floor (h u hu v hv)
  calc (diam (fun a b : Qb D L ne => qdist a b) S : ℝ) ≤ (⌊W⌋₊ : ℝ) := by exact_mod_cast this
    _ ≤ W := Nat.floor_le hW

lemma partner (β γ : ℝ) (n : ℕ) (N : Finset (Qb D L ne)) (k : ℕ) (hw : 0 ≤ wScale β n k)
    (x : Qb D L ne) (hx : x ∈ levelSet qdist β γ n N (k + 1)) :
    x ∈ levelSet qdist β γ n N k ∧ ∃ u ∈ levelSet qdist β γ n N k,
      wScale β n k / 2 < (qdist x u : ℝ) ∧ (qdist x u : ℝ) ≤ wScale β n k / 2 + bScale β γ n k := by
  classical
  simp only [levelSet, Finset.mem_filter] at hx
  obtain ⟨hxk, hnc⟩ := hx
  refine ⟨hxk, ?_⟩
  set Nk := levelSet qdist β γ n N k
  set W := wScale β n k
  set B := bScale β γ n k
  let C0 : Finset (Qb D L ne) := Nk.filter fun v => (qdist x v : ℝ) ≤ W / 2
  have hxC : x ∈ C0 := by
    simp only [C0, Finset.mem_filter]
    refine ⟨hxk, ?_⟩
    have : qdist x x = 0 := by simp [qdist, tdist]
    rw [this]; simp only [Nat.cast_zero]; linarith
  by_contra hcon
  push Not at hcon
  apply hnc
  refine ⟨C0, ⟨⟨x, hxC⟩, Finset.filter_subset _ _, ?_, ?_⟩, hxC⟩
  · apply diam_le hw
    intro u hu v hv
    simp only [C0, Finset.mem_filter] at hu hv
    have h1 := qdist_triangle u x v
    have h2 : qdist u x = qdist x u := qdist_comm _ _
    have : (qdist u v : ℝ) ≤ qdist u x + qdist x v := by exact_mod_cast h1
    rw [h2] at this
    linarith [hu.2, hv.2]
  · intro u hu v hv
    simp only [C0, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hu hv
    by_contra hle
    push Not at hle
    have hxu : W / 2 < (qdist x u : ℝ) := hu.2 hu.1
    have h1 := qdist_triangle x v u
    have : (qdist x u : ℝ) ≤ qdist x v + qdist v u := by exact_mod_cast h1
    have hvu : qdist v u = qdist u v := qdist_comm _ _
    rw [hvu] at this
    have := hcon u hu.1 hxu
    linarith [hv.2]

end partner

/-! ### Witness sets -/

section witness

variable {D L ne : ℕ} [NeZero L] (β γ : ℝ) (n : ℕ)

/-- the radius of a level-`k` witness set -/
noncomputable def rho : ℕ → ℝ
  | 0 => 0
  | k + 1 => rho k + γ * (n : ℝ) ^ (k + 1)

lemma scale_sum (k : ℕ) : wScale β n k / 2 + bScale β γ n k = γ * (n : ℝ) ^ (k + 1) := by
  unfold wScale bScale; ring

lemma rho_small (hpar : SparsityParams β γ n) : ∀ k, 2 * rho γ n k < wScale β n k / 2 := by
  obtain ⟨hβ, hγ, hn, h1, _⟩ := hpar
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  intro k
  induction k with
  | zero => simp [rho, wScale]; linarith
  | succ k ih =>
    simp only [rho, wScale] at ih ⊢
    have hpow : (0 : ℝ) < (n : ℝ) ^ k := by positivity
    have key : 2 * γ * n ≤ β * (n - 1) := by
      have : β * (1 - 1 / (n : ℝ)) * n = β * (n - 1) := by field_simp
      nlinarith
    rw [pow_succ]
    nlinarith

open Classical in
/-- the possible partners of `x` at level `k` -/
noncomputable def partners (k : ℕ) (x : Qb D L ne) : Finset (Qb D L ne) :=
  Finset.univ.filter (fun u => wScale β n k / 2 < (qdist x u : ℝ) ∧
    (qdist x u : ℝ) ≤ wScale β n k / 2 + bScale β γ n k)

open Classical in
/-- the level-`k` witness sets around `x` -/
noncomputable def wit : ℕ → Qb D L ne → Finset (Finset (Qb D L ne))
  | 0, x => {{x}}
  | k + 1, x => ((wit k x) ×ˢ ((partners β γ n k x).sigma (fun u => wit k u))).image
      (fun p => p.1 ∪ p.2.2)

lemma wit_props (hpar : SparsityParams β γ n) :
    ∀ k (x : Qb D L ne), ∀ S ∈ wit β γ n k x, S.card = 2 ^ k ∧
      ∀ a ∈ S, (qdist x a : ℝ) ≤ rho γ n k := by
  classical
  intro k
  induction k with
  | zero =>
    intro x S hS
    simp only [wit, Finset.mem_singleton] at hS
    subst hS
    refine ⟨by simp, fun a ha => ?_⟩
    rw [Finset.mem_singleton] at ha
    subst ha
    simp [qdist, tdist, rho]
  | succ k ih =>
    intro x S hS
    simp only [wit, Finset.mem_image, Finset.mem_product, Finset.mem_sigma] at hS
    obtain ⟨⟨S1, u, S2⟩, ⟨h1, hu, h2⟩, rfl⟩ := hS
    obtain ⟨c1, r1⟩ := ih x S1 h1
    obtain ⟨c2, r2⟩ := ih u S2 h2
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hsmall := rho_small β γ n hpar k
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have e1 := r1 a ha1
      have e2 := r2 a ha2
      have t := qdist_triangle x a u
      have tc : qdist a u = qdist u a := qdist_comm _ _
      have : (qdist x u : ℝ) ≤ qdist x a + qdist a u := by exact_mod_cast t
      rw [tc] at this
      linarith [hu.1]
    refine ⟨by rw [Finset.card_union_of_disjoint hdisj, c1, c2]; ring, fun a ha => ?_⟩
    have hsc := scale_sum β γ n k
    rcases Finset.mem_union.1 ha with ha | ha
    · have := r1 a ha
      simp only [rho]
      have : (0 : ℝ) ≤ γ * (n : ℝ) ^ (k + 1) := by
        have := hpar.2.1; positivity
      linarith
    · have e2 := r2 a ha
      have t := qdist_triangle x u a
      have : (qdist x a : ℝ) ≤ qdist x u + qdist u a := by exact_mod_cast t
      simp only [rho]
      linarith [hu.2]

lemma wit_cover (hpar : SparsityParams β γ n) (N : Finset (Qb D L ne)) :
    ∀ k (x : Qb D L ne), x ∈ levelSet qdist β γ n N k → ∃ S ∈ wit β γ n k x, S ⊆ N := by
  classical
  intro k
  induction k with
  | zero =>
    intro x hx
    exact ⟨{x}, by simp [wit], by simpa [levelSet] using hx⟩
  | succ k ih =>
    intro x hx
    have hw : 0 ≤ wScale β n k := by
      unfold wScale; have := hpar.1; positivity
    obtain ⟨hxk, u, huk, hu1, hu2⟩ := partner β γ n N k hw x hx
    obtain ⟨S1, h1, s1⟩ := ih x hxk
    obtain ⟨S2, h2, s2⟩ := ih u huk
    refine ⟨S1 ∪ S2, ?_, Finset.union_subset s1 s2⟩
    simp only [wit, Finset.mem_image, Finset.mem_product, Finset.mem_sigma]
    refine ⟨⟨S1, u, S2⟩, ⟨h1, ?_, h2⟩, rfl⟩
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hu1, hu2⟩

lemma partners_card (hpar : SparsityParams β γ n) (k : ℕ) (x : Qb D L ne) :
    ((partners β γ n k x).card : ℝ) ≤ ne * (2 * γ * (n : ℝ) ^ (k + 1) + 1) ^ D := by
  classical
  have hsub : partners β γ n k x ⊆
      Finset.univ.filter fun u : Qb D L ne => qdist x u ≤ ⌊γ * (n : ℝ) ^ (k + 1)⌋₊ := by
    intro u hu
    simp only [partners, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    apply Nat.le_floor
    rw [← scale_sum β γ n k]; exact hu.2
  have h1 := le_trans (Finset.card_le_card hsub) (ball_card x _)
  have h2 : ((ne * (2 * ⌊γ * (n : ℝ) ^ (k + 1)⌋₊ + 1) ^ D : ℕ) : ℝ) ≤
      ne * (2 * γ * (n : ℝ) ^ (k + 1) + 1) ^ D := by
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have := Nat.floor_le (show 0 ≤ γ * (n : ℝ) ^ (k + 1) by have := hpar.2.1; positivity)
    linarith
  calc ((partners β γ n k x).card : ℝ) ≤ ((ne * (2 * ⌊γ * (n : ℝ) ^ (k + 1)⌋₊ + 1) ^ D : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ ≤ _ := h2

lemma wit_card (hpar : SparsityParams β γ n) :
    ∀ k (x : Qb D L ne), ((wit β γ n k x).card : ℝ) ≤
      ((ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D) ^ (2 ^ k - 1) / ((n : ℝ) ^ D) ^ k := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpar.2.2.1
  have hγ := hpar.2.1
  set K0 : ℝ := (ne : ℝ) * (2 * γ * n + 1) ^ D
  set K1 : ℝ := (n : ℝ) ^ D
  have hK1 : 1 ≤ K1 := one_le_pow₀ hn1
  have hK0 : 0 ≤ K0 := by positivity
  have hV : ∀ k (x : Qb D L ne), ((partners β γ n k x).card : ℝ) ≤ K0 * K1 ^ k := by
    intro k x
    refine le_trans (partners_card β γ n hpar k x) ?_
    rw [show K0 * K1 ^ k = ne * ((2 * γ * n + 1) * (n : ℝ) ^ k) ^ D by
      simp only [K0, K1]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm D k]; ring]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    have : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn1
    rw [pow_succ]
    nlinarith
  intro k
  induction k with
  | zero => intro x; simp [wit]
  | succ k ih =>
    intro x
    have hpos : (0 : ℝ) < K1 ^ k := by positivity
    set Wk : ℝ := (K0 * K1) ^ (2 ^ k - 1) with hWk
    have h1 : ((wit β γ n (k + 1) x).card : ℝ) ≤
        (wit β γ n k x).card * ∑ u ∈ partners β γ n k x, ((wit β γ n k u).card : ℝ) := by
      simp only [wit]
      have := Finset.card_image_le (s := (wit β γ n k x) ×ˢ
        ((partners β γ n k x).sigma fun u => wit β γ n k u)) (f := fun p => p.1 ∪ p.2.2)
      rw [Finset.card_product, Finset.card_sigma] at this
      exact_mod_cast this
    have h2 : ∑ u ∈ partners β γ n k x, ((wit β γ n k u).card : ℝ) ≤
        (partners β γ n k x).card * (Wk / K1 ^ k) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun u _ => ih u
    have h3 := ih x
    have hW0 : 0 ≤ Wk := by positivity
    have hc : (0 : ℝ) ≤ (wit β γ n k x).card := Nat.cast_nonneg _
    have hpc : (0 : ℝ) ≤ (partners β γ n k x).card := Nat.cast_nonneg _
    calc ((wit β γ n (k + 1) x).card : ℝ)
        ≤ (Wk / K1 ^ k) * ((K0 * K1 ^ k) * (Wk / K1 ^ k)) := by
          refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 hc) ?_)
          apply mul_le_mul h3 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (hV k x) (by positivity)
      _ = (K0 * K1) ^ (2 ^ (k + 1) - 1) / K1 ^ (k + 1) := by
          have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            rw [pow_succ]; omega
          rw [e, pow_succ, pow_mul, hWk]
          field_simp
          ring

lemma level_prob (hpar : SparsityParams β γ n) (μ : Measure (Qb D L ne → Bool)) (p : ℝ)
    (hμ : IsPBounded μ p) (k : ℕ) (x : Qb D L ne) :
    μ {ω | x ∈ levelSet qdist β γ n (faultSet ω) k} ≤
      ((wit β γ n k x).card : ℝ≥0∞) * ENNReal.ofReal (p ^ 2 ^ k) := by
  classical
  have hsub : {ω : Qb D L ne → Bool | x ∈ levelSet qdist β γ n (faultSet ω) k} ⊆
      ⋃ S ∈ wit β γ n k x, {ω | ∀ a ∈ S, ω a = true} := by
    intro ω hω
    obtain ⟨S, hS, hsub⟩ := wit_cover β γ n hpar (faultSet ω) k x hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨S, hS, fun a ha => ?_⟩
    have := hsub ha
    simpa [faultSet] using this
  calc μ {ω | x ∈ levelSet qdist β γ n (faultSet ω) k}
      ≤ μ (⋃ S ∈ wit β γ n k x, {ω | ∀ a ∈ S, ω a = true}) := measure_mono hsub
    _ ≤ ∑ S ∈ wit β γ n k x, μ {ω | ∀ a ∈ S, ω a = true} := measure_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ wit β γ n k x, ENNReal.ofReal (p ^ 2 ^ k) := by
        apply Finset.sum_le_sum
        intro S hS
        have := hμ.2 S
        rwa [(wit_props β γ n hpar k x S hS).1] at this
    _ = ((wit β γ n k x).card : ℝ≥0∞) * ENNReal.ofReal (p ^ 2 ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma nonempty_prob (hpar : SparsityParams β γ n) (μ : Measure (Qb D L ne → Bool)) (p : ℝ)
    (hp : 0 ≤ p) (hμ : IsPBounded μ p) (k : ℕ) :
    μ {ω | (levelSet qdist β γ n (faultSet ω) k).Nonempty} ≤
      (Fintype.card (Qb D L ne) : ℝ≥0∞) * ENNReal.ofReal
        (((ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D) ^ (2 ^ k - 1) / ((n : ℝ) ^ D) ^ k *
          p ^ 2 ^ k) := by
  classical
  have hsub : {ω : Qb D L ne → Bool | (levelSet qdist β γ n (faultSet ω) k).Nonempty} ⊆
      ⋃ x ∈ (Finset.univ : Finset (Qb D L ne)), {ω | x ∈ levelSet qdist β γ n (faultSet ω) k} := by
    intro ω hω
    obtain ⟨x, hx⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨x, Finset.mem_univ _, hx⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpar.2.2.1
  have hγ := hpar.2.1
  calc μ {ω | (levelSet qdist β γ n (faultSet ω) k).Nonempty}
      ≤ ∑ x ∈ (Finset.univ : Finset (Qb D L ne)), μ {ω | x ∈ levelSet qdist β γ n (faultSet ω) k} :=
        le_trans (measure_mono hsub) (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _x ∈ (Finset.univ : Finset (Qb D L ne)), ENNReal.ofReal
        (((ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D) ^ (2 ^ k - 1) / ((n : ℝ) ^ D) ^ k *
          p ^ 2 ^ k) := by
        apply Finset.sum_le_sum
        intro x _
        refine le_trans (level_prob β γ n hpar μ p hμ k x) ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (wit_card β γ n hpar k x) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

end witness

/-! ### From the cutoff level to the failure event -/

lemma kappa_le_cutoff (lam β : ℝ) (n : ℕ) (dX : ℕ∞) (κ : ℕ)
    (h : dX = ⊤ ∨ ∀ j < κ, 2 * lam * wScale β n j < (dX.toNat : ℝ)) :
    (κ : ℕ∞) ≤ cutoffLevel lam β n dX := by
  unfold cutoffLevel
  apply le_sSup
  refine ⟨κ, fun j hj => ?_, rfl⟩
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (h j hj)

lemma levelSet_anti {α : Type*} [DecidableEq α] (d : α → α → ℕ) (β γ : ℝ) (n : ℕ) (N : Finset α) :
    ∀ k j, j ≤ k → levelSet d β γ n N k ⊆ levelSet d β γ n N j := by
  classical
  intro k
  induction k with
  | zero => intro j hj; rw [Nat.le_zero.1 hj]
  | succ k ih =>
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
    · simp only [levelSet]
      exact le_trans (Finset.filter_subset _ _) (ih j (by omega))

lemma fail_sub {D ne nm q L : ℕ} [NeZero L] (A : CARule D ne nm q)
    (hA : IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 1 ≤ lam)
    (hmu : 1 ≤ mu) (hdef : A.DefectErosionWith L a) (hmsg : A.MessageErosionWith L b)
    (hcl : A.ClusterErosionWith L lam) (hdec : A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0) (κ : ℕ)
    (hκ : (κ : ℕ∞) ≤ cutoffLevel lam β n (A.code.dX (L := L))) :
    {ω : Qb D L ne → Bool | A.netCorr L (indicator (faultSet ω)) + indicator (faultSet ω) ∉
      A.code.xStab} ⊆ {ω | (levelSet qdist β γ n (faultSet ω) κ).Nonempty} := by
  classical
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  apply hω
  apply corollary_3_12 A hA a b lam mu ha hb hlam hmu hdef hmsg hcl hdec β γ n hpar hbw hw0
  intro k hk
  have hkκ : κ ≤ k := by exact_mod_cast le_trans hκ hk
  exact Finset.subset_empty.1 (hne ▸ levelSet_anti qdist β γ n (faultSet ω) k κ hkκ)

/-! ### Elementary estimates -/

lemma four_pow (M : ℕ) : 2 * M ^ 2 ≤ 4 ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 4 ^ (M + 1) = 4 * 4 ^ M by ring]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · norm_num
    · nlinarith

lemma lin_le_pow (M x : ℕ) (hx : 2 * M ≤ x) : M * x ≤ 2 ^ x := by
  induction x, hx using Nat.le_induction with
  | base =>
    have := four_pow M
    rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
    nlinarith
  | succ x hx ih =>
    rw [pow_succ]
    rcases Nat.eq_zero_or_pos M with h0 | hM
    · rw [h0]; simp
    · have : M ≤ M * x := Nat.le_mul_of_pos_right M (by omega)
      nlinarith

lemma n_rpow_le_two (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ (1 / (n : ℝ)) ≤ 2 := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        rw [mul_one_div_cancel hn0.ne']
        simp

/-! ### The bound at a fixed system size -/

lemma card_Qb (D L ne : ℕ) [NeZero L] : Fintype.card (Qb D L ne) = L ^ D * ne := by
  simp [Qb, Site, Fintype.card_prod, Fintype.card_fun, ZMod.card]

lemma main_L {D ne nm q L : ℕ} [NeZero L] (A : CARule D ne nm q)
    (hA : IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 1 ≤ lam)
    (hmu : 1 ≤ mu) (hdef : A.DefectErosionWith L a) (hmsg : A.MessageErosionWith L b)
    (hcl : A.ClusterErosionWith L lam) (hdec : A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0) (κ : ℕ)
    (hκ : (κ : ℕ∞) ≤ cutoffLevel lam β n (A.code.dX (L := L)))
    (hcard : ((L ^ D * ne : ℕ) : ℝ) ≤ 4 ^ 2 ^ κ) (p : ℝ) (hp : 0 < p)
    (hpp : p < 1 / (4 * ((ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D + 1)))
    (μ : Measure (Qb D L ne → Bool)) (hμ : IsPBounded μ p) :
    μ {ω | A.netCorr L (indicator (faultSet ω)) + indicator (faultSet ω) ∉ A.code.xStab}
      ≤ ENNReal.ofReal ((p / (1 / (4 * ((ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D + 1)))) ^ 2 ^ κ) := by
  set K0 : ℝ := (ne : ℝ) * (2 * γ * n + 1) ^ D
  set K1 : ℝ := (n : ℝ) ^ D
  set Q : ℝ := K0 * K1 + 1 with hQ
  have hγ := hpar.2.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpar.2.2.1
  have hK1 : 1 ≤ K1 := one_le_pow₀ hn1
  have hK0 : 0 ≤ K0 := by positivity
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith
  refine le_trans (measure_mono (fail_sub A hA a b lam mu ha hb hlam hmu hdef hmsg hcl hdec
    β γ n hpar hbw hw0 κ hκ)) ?_
  refine le_trans (nonempty_prob β γ n hpar μ p hp.le hμ κ) ?_
  rw [card_Qb, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  -- the combinatorial factor
  have hB : (K0 * K1) ^ (2 ^ κ - 1) / K1 ^ κ ≤ Q ^ 2 ^ κ := by
    have h1 : (K0 * K1) ^ (2 ^ κ - 1) / K1 ^ κ ≤ (K0 * K1) ^ (2 ^ κ - 1) :=
      div_le_self (by positivity) (one_le_pow₀ hK1)
    have h2 : (K0 * K1) ^ (2 ^ κ - 1) ≤ Q ^ (2 ^ κ - 1) :=
      pow_le_pow_left₀ (by positivity) (by rw [hQ]; linarith) _
    have h3 : Q ^ (2 ^ κ - 1) ≤ Q ^ 2 ^ κ := pow_le_pow_right₀ hQ1 (Nat.sub_le _ _)
    linarith
  have hpos : 0 < 4 * Q := by positivity
  have hpq : p / (1 / (4 * Q)) = 4 * Q * p := by field_simp
  rw [hpq]
  have hfac : (K0 * K1) ^ (2 ^ κ - 1) / K1 ^ κ * p ^ 2 ^ κ ≤ (Q * p) ^ 2 ^ κ := by
    calc (K0 * K1) ^ (2 ^ κ - 1) / K1 ^ κ * p ^ 2 ^ κ ≤ Q ^ 2 ^ κ * p ^ 2 ^ κ :=
          mul_le_mul_of_nonneg_right hB (pow_nonneg hp.le _)
      _ = (Q * p) ^ 2 ^ κ := (mul_pow Q p _).symm
  have h4 : (4 * Q * p) ^ 2 ^ κ = 4 ^ 2 ^ κ * (Q * p) ^ 2 ^ κ := by rw [mul_assoc, mul_pow]
  rw [h4]
  have hcard' : ((L ^ D * ne : ℕ) : ℝ) ≤ 4 ^ 2 ^ κ := hcard
  calc ((L ^ D * ne : ℕ) : ℝ) * ((K0 * K1) ^ (2 ^ κ - 1) / K1 ^ κ * p ^ 2 ^ κ)
      ≤ 4 ^ 2 ^ κ * (Q * p) ^ 2 ^ κ := mul_le_mul hcard' hfac (by positivity) (by positivity)
    _ = _ := rfl

end T313

open T313 in
theorem solution {D ne nm q : ℕ} (A : CARule D ne nm q)
    (hA : ∀ L, 0 < L → IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hdef : ∀ L, 0 < L → A.DefectErosionWith L a)
    (hmsg : ∀ L, 0 < L → A.MessageErosionWith L b)
    (hcl : ∀ L, 0 < L → A.ClusterErosionWith L lam)
    (hdec : ∀ L, 0 < L → A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (cX : ℝ) (hcX : 0 < cX) (L₁ : ℕ)
    (hdX : ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ d : ℕ, A.code.dX (L := L) = (d : ℕ∞) → cX * L ≤ d) :
    ∃ α pstar c : ℝ, 0 < α ∧ 0 < pstar ∧ 0 < c ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ p : ℝ, 0 < p → p < pstar →
        ∀ μ : Measure (Qb D L ne → Bool), IsPBounded μ p →
          μ {ω | A.netCorr L (indicator (faultSet ω)) + indicator (faultSet ω) ∉ A.code.xStab}
            ≤ ENNReal.ofReal ((p / pstar) ^ (c * (L : ℝ) ^ α)) := by
  have hparc := hpar
  obtain ⟨hβ, hγ, hn0, h2γ, _⟩ := hpar
  have hn2 : 2 ≤ n := by
    by_contra hc
    have h1 : n = 1 := by omega
    rw [h1] at h2γ
    have : (2 : ℝ) * γ < 0 := by simpa using h2γ
    linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1R : (1 : ℝ) ≤ n := by linarith
  set Q : ℝ := (ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D + 1 with hQ
  have hQ0 : (0 : ℝ) ≤ (ne : ℝ) * (2 * γ * n + 1) ^ D * (n : ℝ) ^ D := by positivity
  have hQ1 : 1 ≤ Q := by rw [hQ]; linarith
  set C3 : ℝ := 4 * lam * β / cX with hC3def
  have hC3 : 0 < C3 := by positivity
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt ((ne : ℝ) * C3 ^ D) (by norm_num : (1 : ℝ) < 2)
  set M : ℕ := n * D + E with hM
  refine ⟨1 / (n : ℝ), 1 / (4 * Q), 1 / (2 * C3 ^ (1 / (n : ℝ))), by positivity, by positivity,
    by positivity, max L₁ ⌈(n : ℝ) ^ (2 * M) * C3⌉₊, ?_⟩
  intro L _ hL p hp hpp μ hμ
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLb : (n : ℝ) ^ (2 * M) * C3 ≤ L := by
    have h := le_trans (le_max_right _ _) hL
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h)
  have h4lb : 0 < 4 * lam * β := by positivity
  have hC3c : C3 * cX = 4 * lam * β := by rw [hC3def]; field_simp
  set m : ℕ := ⌊cX * L / (4 * lam * β)⌋₊ with hm
  have hmR : (n : ℝ) ^ (2 * M) ≤ cX * L / (4 * lam * β) := by
    rw [le_div_iff₀ h4lb, ← hC3c]
    nlinarith
  have hm2M : n ^ (2 * M) ≤ m := by
    apply Nat.le_floor; exact_mod_cast hmR
  have hm0 : m ≠ 0 := by
    have : 1 ≤ n ^ (2 * M) := Nat.one_le_pow _ _ (by omega)
    omega
  set κ : ℕ := Nat.log n m with hκ
  have hκM : 2 * M ≤ κ := Nat.le_log_of_pow_le (by omega) hm2M
  have hpowκ : n ^ κ ≤ m := Nat.pow_log_le_self n hm0
  have hltκ : m < n ^ (κ + 1) := Nat.lt_pow_succ_log_self (by omega) m
  have hLup : (L : ℝ) < C3 * (n : ℝ) ^ (κ + 1) := by
    have h1 := Nat.lt_floor_add_one (cX * L / (4 * lam * β))
    rw [← hm] at h1
    have h2 : ((m : ℕ) : ℝ) + 1 ≤ ((n ^ (κ + 1) : ℕ) : ℝ) := by exact_mod_cast hltκ
    push_cast at h2
    have h3 : cX * L / (4 * lam * β) < (n : ℝ) ^ (κ + 1) := by linarith
    rw [div_lt_iff₀ h4lb, ← hC3c] at h3
    nlinarith
  -- the cutoff level is at least `κ`
  have hκcut : (κ : ℕ∞) ≤ cutoffLevel lam β n (A.code.dX (L := L)) := by
    apply kappa_le_cutoff
    by_cases htop : A.code.dX (L := L) = ⊤
    · exact Or.inl htop
    · right
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 htop
      have hcd := hdX L hL1 d hd.symm
      intro j hj
      rw [← hd, ENat.toNat_natCast]
      have hjm : n ^ j < m := by
        have : n ^ j < n ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        have : n ^ (j + 1) ≤ n ^ κ := Nat.pow_le_pow_right (by omega) hj
        omega
      have hjmR : ((n : ℝ) ^ j) < (m : ℝ) := by exact_mod_cast hjm
      have hmle : (m : ℝ) ≤ cX * L / (4 * lam * β) := Nat.floor_le (by positivity)
      rw [le_div_iff₀ h4lb] at hmle
      have := mul_lt_mul_of_pos_left hjmR h4lb
      unfold wScale
      nlinarith
  -- the number of qubits is small compared with `4 ^ 2 ^ κ`
  have hcard : ((L ^ D * ne : ℕ) : ℝ) ≤ 4 ^ 2 ^ κ := by
    push_cast
    have hL0R : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h1 : (L : ℝ) ^ D ≤ (C3 * (n : ℝ) ^ (κ + 1)) ^ D := pow_le_pow_left₀ hL0R hLup.le D
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h3 : ((n : ℝ) ^ (κ + 1)) ^ D ≤ (2 : ℝ) ^ (n * D * (κ + 1)) := by
      rw [← pow_mul, show n * D * (κ + 1) = n * ((κ + 1) * D) by ring,
        pow_mul (2 : ℝ) n ((κ + 1) * D)]
      exact pow_le_pow_left₀ (by positivity) h2 _
    have h4 : E + n * D * (κ + 1) ≤ 2 ^ (κ + 1) := by
      have h5 := lin_le_pow M (κ + 1) (by omega)
      have h6 : E + n * D * (κ + 1) ≤ M * (κ + 1) := by rw [hM]; nlinarith
      omega
    calc (L : ℝ) ^ D * ne ≤ (C3 * (n : ℝ) ^ (κ + 1)) ^ D * ne :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = (ne * C3 ^ D) * ((n : ℝ) ^ (κ + 1)) ^ D := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ E * (2 : ℝ) ^ (n * D * (κ + 1)) :=
          mul_le_mul hE.le h3 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (E + n * D * (κ + 1)) := by rw [pow_add]
      _ ≤ (2 : ℝ) ^ (2 ^ (κ + 1)) := pow_le_pow_right₀ (by norm_num) h4
      _ = 4 ^ 2 ^ κ := by rw [pow_succ, mul_comm, pow_mul]; norm_num
  have hmain := main_L A (hA L hL0) a b lam mu ha hb hlam hmu (hdef L hL0) (hmsg L hL0)
    (hcl L hL0) (hdec L hL0) β γ n hparc hbw hw0 κ hκcut hcard p hp hpp μ hμ
  refine le_trans hmain (ENNReal.ofReal_le_ofReal ?_)
  have hQ4 : 0 < 4 * Q := by positivity
  have hx0 : 0 < p / (1 / (4 * Q)) := by positivity
  have hx1 : p / (1 / (4 * Q)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hpp.le
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_ge hx0 hx1
  -- the exponent comparison
  have hα : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have h1 : (L : ℝ) ^ (1 / (n : ℝ)) ≤ (C3 * (n : ℝ) ^ (κ + 1)) ^ (1 / (n : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hLup.le hα
  have e1 : ((n : ℝ) ^ (κ + 1)) ^ (1 / (n : ℝ)) =
      (n : ℝ) ^ (((κ + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have e2 : ((n : ℝ) ^ (1 / (n : ℝ))) ^ (κ + 1) =
      (n : ℝ) ^ ((1 / (n : ℝ)) * ((κ + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have h2 : (C3 * (n : ℝ) ^ (κ + 1)) ^ (1 / (n : ℝ)) =
      C3 ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (1 / (n : ℝ))) ^ (κ + 1) := by
    rw [Real.mul_rpow hC3.le (by positivity), e1, e2, mul_comm (((κ + 1 : ℕ) : ℝ))]
  have h3 : ((n : ℝ) ^ (1 / (n : ℝ))) ^ (κ + 1) ≤ 2 ^ (κ + 1) :=
    pow_le_pow_left₀ (by positivity) (n_rpow_le_two n (by omega)) _
  have hC3a : 0 < C3 ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hC3 _
  push_cast
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  calc (L : ℝ) ^ (1 / (n : ℝ)) ≤ C3 ^ (1 / (n : ℝ)) * 2 ^ (κ + 1) := by
        rw [h2] at h1; exact le_trans h1 (mul_le_mul_of_nonneg_left h3 hC3a.le)
    _ = 2 ^ κ * (2 * C3 ^ (1 / (n : ℝ))) := by ring
