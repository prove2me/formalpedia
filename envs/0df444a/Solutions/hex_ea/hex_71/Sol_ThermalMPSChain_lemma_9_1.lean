-- Prove2me | solution 1 for ThermalMPSChain.lemma_9_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:13:08.841176+00:00
-- url     : https://prove2.me/submissions/b947a374-dc3c-45e7-b164-2b27a080d823

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_28.hex_b3.Def_ThermalMPSChain_Hamiltonian
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
import Definitions.hex_af.hex_f5.Def_ThermalMPSChain_Araki
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L82Aux

variable {n : ℕ}

open scoped Matrix.Norms.Operator in
lemma exp_prod_series (H H' : Op n) (β : ℝ) :
    HasSum (fun t : ℕ => ∑ k ∈ Finset.range (t + 1),
        ((k ! : ℂ)⁻¹ • ((-(β : ℂ)) • H) ^ k) * (((t - k) ! : ℂ)⁻¹ • ((β : ℂ) • H') ^ (t - k)))
      (NormedSpace.exp ((-(β : ℂ)) • H) * NormedSpace.exp ((β : ℂ) • H')) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((-(β : ℂ)) • H)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β : ℂ) • H')
  have hs1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((-(β : ℂ)) • H)
  have hs2 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((β : ℂ) • H')
  have := hasSum_sum_range_mul_of_summable_norm hs1 hs2
  rw [h1.tsum_eq, h2.tsum_eq] at this
  exact this

lemma exp_prod_series' (H H' : Op n) (β : ℝ) :
    HasSum (fun t : ℕ => ∑ k ∈ Finset.range (t + 1),
        ((k ! : ℂ)⁻¹ • ((-(β : ℂ)) • H) ^ k) * (((t - k) ! : ℂ)⁻¹ • ((β : ℂ) • H') ^ (t - k)))
      (NormedSpace.exp ((-(β : ℂ)) • H) * NormedSpace.exp ((β : ℂ) • H')) :=
  exp_prod_series H H' β

lemma scal_eq (β : ℝ) (t k : ℕ) (hkt : k ≤ t) :
    (k ! : ℂ)⁻¹ * (-(β : ℂ)) ^ k * (((t - k) ! : ℂ)⁻¹ * (β : ℂ) ^ (t - k)) =
      (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) * (((t.choose k : ℕ) : ℂ) * (-1 : ℂ) ^ k) := by
  rw [Nat.cast_choose ℂ hkt]
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((t - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t - k)
  have h3 : (t ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hpow : (β : ℂ) ^ t = (β : ℂ) ^ k * (β : ℂ) ^ (t - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkt]
  push_cast
  rw [hpow, neg_pow]
  field_simp

lemma term_eq (H H' : Op n) (β : ℝ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1),
        ((k ! : ℂ)⁻¹ • ((-(β : ℂ)) • H) ^ k) * (((t - k) ! : ℂ)⁻¹ • ((β : ℂ) • H') ^ (t - k)) =
      (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ k ∈ Finset.range (t + 1),
        ((t.choose k : ℕ) : ℂ) • ((-H) ^ k * H' ^ (t - k)) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt : k ≤ t := by simp at hk; omega
  have hneg : (-H) = (-1 : ℂ) • H := by simp
  rw [hneg, smul_pow, smul_pow, smul_pow, smul_smul, smul_smul, smul_mul_smul_comm,
    smul_mul_assoc, smul_smul, smul_smul]
  congr 1
  rw [scal_eq β t k hkt]
  ring

lemma binom (H H' : Op n) (t : ℕ) (Y : Op n) :
    (-1 : ℂ) ^ t • (fun Z => H * Z - Z * H')^[t] Y =
      ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) • ((-H) ^ k * Y * H' ^ (t - k)) := by
  set x : Module.End ℂ (Op n) := LinearMap.mulLeft ℂ (-H) with hx
  set y : Module.End ℂ (Op n) := LinearMap.mulRight ℂ H' with hy
  have hcomm : Commute x y := LinearMap.commute_mulLeft_right (-H) H'
  have hxy : ∀ Z, (x + y) Z = -(H * Z - Z * H') := by
    intro Z
    simp [hx, hy]
    abel
  have hit : ∀ m : ℕ, ((x + y) ^ m) Y = (-1 : ℂ) ^ m • (fun Z => H * Z - Z * H')^[m] Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hxy, Function.iterate_succ_apply',
        pow_succ, mul_comm, ← smul_smul, neg_one_smul]
      exact smul_neg _ _
  rw [← hit, hcomm.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [show ((t.choose k : ℕ) : Module.End ℂ (Op n)) = ((t.choose k : ℕ) : ℂ) • (1 : Module.End ℂ (Op n)) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, hx, hy,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_assoc]

end L82Aux

namespace L82Aux

variable {n : ℕ}

lemma supp_mono {X : Op n} {S T : Set (Fin n)} (hX : IsSupportedOn X S) (hST : S ⊆ T) :
    IsSupportedOn X T := by
  obtain ⟨OS, hOS⟩ := hX
  refine ⟨fun u v => if (∀ i : T, i.1 ∉ S → u i = v i) then
    OS (fun i : S => u ⟨i.1, hST i.2⟩) (fun i : S => v ⟨i.1, hST i.2⟩) else 0, fun x y => ?_⟩
  rw [hOS]
  by_cases h1 : ∀ i, i ∉ S → x i = y i
  · have h2 : ∀ i, i ∉ T → x i = y i := fun i hi => h1 i (fun hs => hi (hST hs))
    have h3 : ∀ i : T, i.1 ∉ S → x i = y i := fun i hi => h1 i hi
    rw [if_pos h1, if_pos h2]
    beta_reduce
    rw [if_pos h3]
  · rw [if_neg h1]
    by_cases h2 : ∀ i, i ∉ T → x i = y i
    · rw [if_pos h2]
      have h3 : ¬ ∀ i : T, i.1 ∉ S → x i = y i := by
        intro h
        apply h1
        intro i hi
        by_cases hiT : i ∈ T
        · exact h ⟨i, hiT⟩ hi
        · exact h2 i hiT
      beta_reduce
      rw [if_neg h3]
    · rw [if_neg h2]

lemma supp_add {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X + Y) S := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  refine ⟨OX + OY, fun x y => ?_⟩
  rw [Matrix.add_apply, hOX, hOY]
  split_ifs <;> simp

lemma supp_smul {X : Op n} {S : Set (Fin n)} (c : ℂ) (hX : IsSupportedOn X S) :
    IsSupportedOn (c • X) S := by
  obtain ⟨OX, hOX⟩ := hX
  refine ⟨c • OX, fun x y => ?_⟩
  rw [Matrix.smul_apply, hOX]
  split_ifs <;> simp

lemma supp_sub {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X - Y) S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ Y]
  exact supp_add hX (supp_smul _ hY)

lemma supp_zero (S : Set (Fin n)) : IsSupportedOn (0 : Op n) S :=
  ⟨0, fun x y => by split_ifs <;> simp⟩

lemma supp_sum {ι : Type} (t : Finset ι) (X : ι → Op n) {S : Set (Fin n)}
    (h : ∀ i ∈ t, IsSupportedOn (X i) S) : IsSupportedOn (∑ i ∈ t, X i) S := by
  induction t using Finset.induction_on with
  | empty => simpa using supp_zero S
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact supp_add (h a (Finset.mem_insert_self _ _)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma supp_mul {X Y : Op n} {S : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y S) :
    IsSupportedOn (X * Y) S := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  refine ⟨OX * OY, fun x y => ?_⟩
  set e := Equiv.piEquivPiSubtypeProd (fun i : Fin n => i ∈ S) (fun _ => Fin 2) with he
  rw [Matrix.mul_apply]
  rw [Fintype.sum_equiv e (fun z => X x z * Y z y) (fun q => X x (e.symm q) * Y (e.symm q) y)
    (fun z => by simp)]
  rw [Fintype.sum_prod_type]
  have hres : ∀ (zS : {i // i ∈ S} → Fin 2) (zSc : {i // ¬ i ∈ S} → Fin 2),
      (fun i : ↥S => (e.symm (zS, zSc)) i.1) = zS := by
    intro zS zSc; funext i
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
  have hoff : ∀ (zS : {i // i ∈ S} → Fin 2) (zSc : {i // ¬ i ∈ S} → Fin 2) (i : Fin n) (hi : i ∉ S),
      (e.symm (zS, zSc)) i = zSc ⟨i, hi⟩ := by
    intro zS zSc i hi
    simp [he, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hinner : ∀ zS : {i // i ∈ S} → Fin 2,
      ∑ zSc : {i // ¬ i ∈ S} → Fin 2, X x (e.symm (zS, zSc)) * Y (e.symm (zS, zSc)) y =
        if (∀ i, i ∉ S → x i = y i) then OX (fun i : ↥S => x i) zS * OY zS (fun i : ↥S => y i)
        else 0 := by
    intro zS
    rw [Finset.sum_eq_single (fun i : {i // ¬ i ∈ S} => x i.1)]
    · rw [hOX, hOY, hres]
      have c1 : ∀ i, i ∉ S → x i = (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i := by
        intro i hi; rw [hoff _ _ i hi]
      rw [if_pos c1]
      by_cases hxy : ∀ i, i ∉ S → x i = y i
      · have c2 : ∀ i, i ∉ S → (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i = y i := by
          intro i hi; rw [hoff _ _ i hi]; exact hxy i hi
        rw [if_pos c2, if_pos hxy]
      · have c2 : ¬ ∀ i, i ∉ S → (e.symm (zS, fun i : {i // ¬ i ∈ S} => x i.1)) i = y i := by
          intro h; apply hxy; intro i hi; have := h i hi; rwa [hoff _ _ i hi] at this
        rw [if_neg c2, if_neg hxy, mul_zero]
    · intro zSc _ hne
      rw [hOX]
      have c1 : ¬ ∀ i, i ∉ S → x i = (e.symm (zS, zSc)) i := by
        intro h; apply hne; funext i
        have := h i.1 i.2
        rw [hoff _ _ i.1 i.2] at this
        exact this.symm
      rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  by_cases hxy : ∀ i, i ∉ S → x i = y i
  · simp only [if_pos hxy, Matrix.mul_apply]
  · simp only [if_neg hxy, Finset.sum_const_zero]

lemma supp_comm {X Y : Op n} {S T : Set (Fin n)} (hX : IsSupportedOn X S) (hY : IsSupportedOn Y T)
    (hST : Disjoint S T) : X * Y = Y * X := by
  obtain ⟨OX, hOX⟩ := hX
  obtain ⟨OY, hOY⟩ := hY
  have hdis : ∀ i, i ∈ S → i ∉ T := fun i hS hT => Set.disjoint_left.mp hST hS hT
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  set z1 : Config n := fun i => if i ∈ S then y i else x i with hz1
  set z2 : Config n := fun i => if i ∈ T then y i else x i with hz2
  have hL : ∑ z, X x z * Y z y = X x z1 * Y z1 y := by
    apply Finset.sum_eq_single z1
    · intro z _ hz
      rw [hOX, hOY]
      by_cases c1 : ∀ i, i ∉ S → x i = z i
      · by_cases c2 : ∀ i, i ∉ T → z i = y i
        · exfalso; apply hz; funext i
          by_cases hi : i ∈ S
          · simp only [hz1, if_pos hi]; exact c2 i (hdis i hi)
          · simp only [hz1, if_neg hi]; exact (c1 i hi).symm
        · rw [if_neg c2, mul_zero]
      · rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ z, Y x z * X z y = Y x z2 * X z2 y := by
    apply Finset.sum_eq_single z2
    · intro z _ hz
      rw [hOY, hOX]
      by_cases c1 : ∀ i, i ∉ T → x i = z i
      · by_cases c2 : ∀ i, i ∉ S → z i = y i
        · exfalso; apply hz; funext i
          by_cases hi : i ∈ T
          · simp only [hz2, if_pos hi]; exact c2 i (fun hs => hdis i hs hi)
          · simp only [hz2, if_neg hi]; exact (c1 i hi).symm
        · rw [if_neg c2, mul_zero]
      · rw [if_neg c1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR, hOX, hOX, hOY, hOY]
  have a1 : ∀ i, i ∉ S → x i = z1 i := by intro i hi; simp [hz1, hi]
  have a2 : ∀ i, i ∉ T → x i = z2 i := by intro i hi; simp [hz2, hi]
  rw [if_pos a1, if_pos a2]
  have r1 : (fun i : ↥S => z1 i.1) = (fun i : ↥S => y i.1) := by
    funext i; simp [hz1, i.2]
  have r2 : (fun i : ↥T => z1 i.1) = (fun i : ↥T => x i.1) := by
    funext i
    have hnS : i.1 ∉ S := fun h => hdis i.1 h i.2
    simp [hz1, hnS]
  have r3 : (fun i : ↥T => z2 i.1) = (fun i : ↥T => y i.1) := by
    funext i; simp [hz2, i.2]
  have r4 : (fun i : ↥S => z2 i.1) = (fun i : ↥S => x i.1) := by
    funext i; simp [hz2, hdis i.1 i.2]
  rw [r1, r2, r3, r4]
  by_cases hc : ∀ i, i ∉ S → i ∉ T → x i = y i
  · have c1 : ∀ i, i ∉ T → z1 i = y i := by
      intro i hi
      by_cases his : i ∈ S
      · simp [hz1, his]
      · simp [hz1, his]; exact hc i his hi
    have c2 : ∀ i, i ∉ S → z2 i = y i := by
      intro i hi
      by_cases hit : i ∈ T
      · simp [hz2, hit]
      · simp [hz2, hit]; exact hc i hi hit
    rw [if_pos c1, if_pos c2]
    ring
  · have c1 : ¬ ∀ i, i ∉ T → z1 i = y i := by
      intro h; apply hc; intro i his hit
      have := h i hit; simpa [hz1, his] using this
    have c2 : ¬ ∀ i, i ∉ S → z2 i = y i := by
      intro h; apply hc; intro i his hit
      have := h i his; simpa [hz2, hit] using this
    rw [if_neg c1, if_neg c2, mul_zero, mul_zero]

lemma opNorm_mul_le (X Y : Op n) : opNorm (X * Y) ≤ opNorm X * opNorm Y := by
  unfold opNorm; rw [map_mul]; exact norm_mul_le _ _

lemma opNorm_sub_le (X Y : Op n) : opNorm (X - Y) ≤ opNorm X + opNorm Y := by
  unfold opNorm; rw [map_sub]; exact norm_sub_le _ _

lemma opNorm_nonneg (X : Op n) : 0 ≤ opNorm X := by unfold opNorm; exact norm_nonneg _

lemma opNorm_sum_le {ι : Type} (t : Finset ι) (X : ι → Op n) :
    opNorm (∑ i ∈ t, X i) ≤ ∑ i ∈ t, opNorm (X i) := by
  unfold opNorm; rw [map_sum]; exact norm_sum_le _ _

lemma comm_bound (A B : Op n) (hA : opNorm A ≤ 1) :
    opNorm (A * B - B * A) ≤ 2 * opNorm B := by
  have h1 := opNorm_sub_le (A * B) (B * A)
  have h2 := opNorm_mul_le A B
  have h3 := opNorm_mul_le B A
  have hB := opNorm_nonneg B
  have h4 : opNorm A * opNorm B ≤ opNorm B := by nlinarith [opNorm_nonneg A]
  have h5 : opNorm B * opNorm A ≤ opNorm B := by nlinarith [opNorm_nonneg A]
  linarith




section araki

variable {K : ℕ}

lemma W_eq (H : KLocalLine n K) (Y : Op n) :
    ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j Y = H.ham * Y - Y * H.hamRest := by
  have hK : 2 ≤ K := H.two_le
  have hfirst : (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) =
      (Finset.Icc 1 (n + 1 - K)).filter (fun j => j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have hstep : ∀ j, H.arakiStep j Y =
      (H.term j * Y - Y * H.term j) + (if j = 1 then Y * H.term j else 0) := by
    intro j
    unfold KLocalLine.arakiStep
    by_cases h : j = 1
    · subst h; simp
    · simp [h]
  simp only [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_filter]
  unfold KLocalLine.hamRest KLocalLine.hamFirst KLocalLine.ham
  rw [hfirst, mul_sub, Finset.mul_sum (s := (Finset.Icc 1 (n + 1 - K)).filter (fun j => j = 1))]
  abel

lemma supp_one (S : Set (Fin n)) : IsSupportedOn (1 : Op n) S := by
  refine ⟨1, fun x y => ?_⟩
  simp only [Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hoff : ∀ i, i ∉ S → x i = y i
    · rw [if_pos hoff, if_neg hxy]
      have : (fun i : ↥S => x i) ≠ (fun i : ↥S => y i) := by
        intro h
        apply hxy
        funext i
        by_cases hi : i ∈ S
        · exact congrFun h ⟨i, hi⟩
        · exact hoff i hi
      rw [if_neg this]
    · rw [if_neg hoff, if_neg hxy]

lemma opNorm_one : opNorm (1 : Op n) ≤ 1 := by
  unfold opNorm
  rw [map_one]
  exact ContinuousLinearMap.norm_id_le

lemma foldl_bound (H : KLocalLine n K) (ℓ : ℕ) :
    ∀ (l : List ℕ) (Y : Op n) (c : ℝ),
      (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K) ∧ j + K - 1 ≤ ℓ) →
      IsSupportedOn Y (prefixSet n ℓ) → opNorm Y ≤ c →
      IsSupportedOn (l.foldl (fun Z j => H.arakiStep j Z) Y) (prefixSet n ℓ) ∧
        opNorm (l.foldl (fun Z j => H.arakiStep j Z) Y) ≤ 2 ^ l.length * c := by
  intro l
  induction l with
  | nil => intro Y c _ hY hc; simpa using ⟨hY, hc⟩
  | cons j l ih =>
    intro Y c hl hY hc
    have hj := hl j (List.mem_cons_self)
    have hHs : IsSupportedOn (H.term j) (prefixSet n ℓ) := by
      apply supp_mono (H.supported j hj.1)
      intro i hi
      simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi ⊢
      have := Finset.mem_Icc.mp hj.1
      omega
    have hc0 : 0 ≤ c := le_trans (opNorm_nonneg Y) hc
    have hs1 : IsSupportedOn (H.arakiStep j Y) (prefixSet n ℓ) := by
      unfold KLocalLine.arakiStep
      split_ifs with h
      · subst h; exact supp_mul hHs hY
      · exact supp_sub (supp_mul hHs hY) (supp_mul hY hHs)
    have hs2 : opNorm (H.arakiStep j Y) ≤ 2 * c := by
      unfold KLocalLine.arakiStep
      have hn := H.norm_le j hj.1
      split_ifs with h
      · subst h
        have := opNorm_mul_le (H.term 1) Y
        have : opNorm (H.term 1) * opNorm Y ≤ c := by
          calc opNorm (H.term 1) * opNorm Y ≤ 1 * c :=
                mul_le_mul hn hc (opNorm_nonneg _) zero_le_one
            _ = c := one_mul c
        linarith
      · have := comm_bound (H.term j) Y hn
        linarith
    have := ih (H.arakiStep j Y) (2 * c) (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')) hs1 hs2
    rw [List.foldl_cons, List.length_cons, pow_succ]
    refine ⟨this.1, ?_⟩
    calc opNorm (l.foldl (fun Z j => H.arakiStep j Z) (H.arakiStep j Y)) ≤ 2 ^ l.length * (2 * c) :=
          this.2
      _ = 2 ^ l.length * 2 * c := by ring

end araki


section growth

lemma Icc_union (l j K : ℕ) (hj1 : 1 ≤ j) (hjl : j ≤ l) :
    Finset.Icc 1 l ∪ Finset.Icc j (j + K - 1) = Finset.Icc 1 (max l (j + K - 1)) := by
  ext m
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

lemma union_snoc (K s N' : ℕ) (e : Fin s → Fin N') (x : Fin N') :
    growthUnion K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) =
      growthUnion K (fun r => (e r).val + 1) ∪ edgeSites K (x.val + 1) := by
  ext m
  simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  rw [Fin.exists_fin_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]


lemma valid_snoc (K s N' : ℕ) (hs : 1 ≤ s) (hK : 1 ≤ K) (e : Fin s → Fin N') (x : Fin N') (l : ℕ)
    (he : IsValidGrowth K (fun r => (e r).val + 1))
    (hu : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 l) (hx1 : x.val + 1 ≤ l) :
    IsValidGrowth K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1) := by
  obtain ⟨_, h0, hstep⟩ := he
  refine ⟨Nat.succ_pos s, ?_, ?_⟩
  · intro r hr
    have hr' : r = Fin.castSucc ⟨0, hs⟩ := Fin.ext (by simp [hr])
    subst hr'
    simp only [Fin.snoc_castSucc]
    exact h0 ⟨0, hs⟩ rfl
  · intro r hr
    induction r using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      refine ⟨x.val + 1, ?_⟩
      rw [Finset.mem_inter]
      constructor
      · simp only [edgeSites, Finset.mem_Icc]; omega
      · have hmem : x.val + 1 ∈ growthUnion K (fun r => (e r).val + 1) := by
          rw [hu]; simp only [Finset.mem_Icc]; omega
        simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
        obtain ⟨r', hr'⟩ := hmem
        rw [Finset.mem_biUnion]
        refine ⟨Fin.castSucc r', ?_, ?_⟩
        · simp [Fin.castSucc_lt_last]
        · simpa [Fin.snoc_castSucc] using hr'
    | cast r' =>
      simp only [Fin.snoc_castSucc]
      have hr' : 0 < r'.val := by simpa using hr
      obtain ⟨m, hm⟩ := hstep r' hr'
      refine ⟨m, ?_⟩
      rw [Finset.mem_inter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      rw [Finset.mem_biUnion] at hm ⊢
      obtain ⟨r'', hr'', hm2⟩ := hm.2
      refine ⟨Fin.castSucc r'', ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'' ⊢
        exact Fin.castSucc_lt_castSucc_iff.mpr hr''
      · simpa [Fin.snoc_castSucc] using hm2



lemma valid_init (K s N' : ℕ) (hs : 1 ≤ s) (e : Fin s → Fin N') (x : Fin N')
    (h : IsValidGrowth K (fun r : Fin (s + 1) => ((Fin.snoc e x : Fin (s + 1) → Fin N') r).val + 1)) :
    IsValidGrowth K (fun r => (e r).val + 1) ∧
      (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty := by
  obtain ⟨_, h0, hstep⟩ := h
  refine ⟨⟨hs, ?_, ?_⟩, ?_⟩
  · intro r hr
    have := h0 (Fin.castSucc r) (by simpa using hr)
    simpa [Fin.snoc_castSucc] using this
  · intro r hr
    have := hstep (Fin.castSucc r) (by simpa using hr)
    simp only [Fin.snoc_castSucc] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [Finset.mem_inter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Finset.mem_biUnion] at hm ⊢
    obtain ⟨q1, hq1, hm2⟩ := hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1
    have hq2 : q1.val < s := by
      have := Fin.lt_def.mp hq1
      simp at this
      omega
    refine ⟨⟨q1.val, hq2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_def] at hq1 ⊢
      simpa using hq1
    · have hc : q1 = Fin.castSucc ⟨q1.val, hq2⟩ := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc] at hm2
      exact hm2
  · have := hstep (Fin.last s) (by simp; omega)
    simp only [Fin.snoc_last] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [Finset.mem_inter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Finset.mem_biUnion] at hm
    obtain ⟨q1, hq1, hm2⟩ := hm.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq1
    have hq2 : q1.val < s := by
      have := Fin.lt_def.mp hq1
      simpa using this
    simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨⟨q1.val, hq2⟩, ?_⟩
    have hc : q1 = Fin.castSucc ⟨q1.val, hq2⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc] at hm2
    exact hm2

end growth


section growth2

variable {K : ℕ}

lemma valid_interval (hK : 2 ≤ K) : ∀ (t : ℕ) (e : Fin t → Fin (n + 1 - K)),
    IsValidGrowth K (fun r => (e r).val + 1) →
      ∃ m, growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m ∧ m ≤ n ∧ 1 ≤ m := by
  intro t
  induction t with
  | zero => intro e h; exact absurd h.1 (lt_irrefl 0)
  | succ t ih =>
    intro e h
    by_cases ht : t = 0
    · subst ht
      have h0 := h.2.1 0 rfl
      simp only [edgeSites, Finset.mem_Icc] at h0
      have he0 : (e 0).val = 0 := by omega
      have hN : 0 < n + 1 - K := (e 0).pos
      refine ⟨K, ?_, by omega, by omega⟩
      ext v
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc]
      constructor
      · rintro ⟨r, hr⟩
        have : r = 0 := Fin.ext (by have := r.isLt; simp)
        subst this
        omega
      · intro hv
        exact ⟨0, by omega⟩
    · rw [← Fin.snoc_init_self e] at h ⊢
      obtain ⟨hv, hmeet⟩ := valid_init K t (n + 1 - K) (by omega) (Fin.init e) (e (Fin.last t)) h
      obtain ⟨m, hm, hmn, hm1⟩ := ih (Fin.init e) hv
      rw [hm] at hmeet
      obtain ⟨v, hv1⟩ := hmeet
      rw [Finset.mem_inter] at hv1
      simp only [edgeSites, Finset.mem_Icc] at hv1
      have hx := (e (Fin.last t)).isLt
      refine ⟨max m ((e (Fin.last t)).val + 1 + K - 1), ?_, ?_, ?_⟩
      · rw [union_snoc, hm, edgeSites, Icc_union _ _ _ (by omega) (by omega)]
      · omega
      · omega

lemma sum_GS (hK : 2 ≤ K) (t : ℕ) (F : (Fin t → Fin (n + 1 - K)) → Op n) :
    ∑ ℓ ∈ Finset.range (n + 1), ∑ e ∈ growthSeqs K n t ℓ, F e =
      ∑ e ∈ Finset.univ.filter (fun e : Fin t → Fin (n + 1 - K) =>
        IsValidGrowth K (fun r => (e r).val + 1)), F e := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_range, growthSeqs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, _, hv, _⟩; exact hv
    · intro hv
      obtain ⟨m, hm, hmn, _⟩ := valid_interval hK t e hv
      exact ⟨m, by omega, hv, hm⟩
  · intro ℓ₁ _ ℓ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    have := h1.2.symm.trans h2.2
    by_cases hz : ℓ₁ = 0
    · by_cases hz2 : ℓ₂ = 0
      · omega
      · have : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by rw [this]; simp; omega
        simp at this; omega
    · have h3 : ℓ₁ ∈ Finset.Icc 1 ℓ₂ := by rw [← this]; simp; omega
      have h4 : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by
        rw [this]; simp at h3 ⊢; omega
      simp at h3 h4
      omega

end growth2


section chains

variable {K : ℕ}

/-- the operator `W_{j_t} ∘ ⋯ ∘ W_{j_1}(I)` along an index sequence -/
noncomputable def chain (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) : Op n :=
  (List.ofFn (fun s => (e s).val + 1)).foldl (fun Z j => H.arakiStep j Z) 1

lemma chain_snoc (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) :
    chain H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) = H.arakiStep (x.val + 1) (chain H e) := by
  unfold chain
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma arakiStep_sum (H : KLocalLine n K) (j : ℕ) {ι : Type} (s : Finset ι) (f : ι → Op n) :
    H.arakiStep j (∑ i ∈ s, f i) = ∑ i ∈ s, H.arakiStep j (f i) := by
  unfold KLocalLine.arakiStep
  split_ifs
  · rw [Finset.mul_sum]
  · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

lemma arakiStep_zero (H : KLocalLine n K) (j : ℕ) : H.arakiStep j 0 = 0 := by
  unfold KLocalLine.arakiStep; split_ifs <;> simp

lemma sum_Icc_fin (N : ℕ) (g : ℕ → Op n) :
    ∑ j ∈ Finset.Icc 1 N, g j = ∑ x : Fin N, g (x.val + 1) := by
  rw [Finset.sum_bij' (fun j _ => (⟨j - 1, by simp at *; omega⟩ : Fin N)) (fun x _ => x.val + 1)]
  · intro j _; simp
  · intro x _; simp
  · intro j hj; simp at hj ⊢; omega
  · intro x _; simp
  · intro j hj; simp at hj ⊢; congr 1; omega

lemma chain_supp (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (m : ℕ)
    (hm : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m) :
    IsSupportedOn (chain H e) (prefixSet n m) ∧ opNorm (chain H e) ≤ 2 ^ t := by
  have hK : 2 ≤ K := H.two_le
  have := foldl_bound H m (List.ofFn (fun s => (e s).val + 1)) 1 1 (by
    intro j hj
    rw [List.mem_ofFn] at hj
    obtain ⟨s, rfl⟩ := hj
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_Icc]; have := (e s).isLt; omega
    · have hsub : edgeSites K ((e s).val + 1) ⊆ Finset.Icc 1 m := by
        rw [← hm]
        exact Finset.subset_biUnion_of_mem (fun r => edgeSites K ((e r).val + 1)) (Finset.mem_univ s)
      have hmem : (e s).val + 1 + K - 1 ∈ edgeSites K ((e s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega) (supp_one _) opNorm_one
  simpa [chain, List.length_ofFn] using this

lemma vanish (H : KLocalLine n K) {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K))
    (m : ℕ) (hm : growthUnion K (fun r => (e r).val + 1) = Finset.Icc 1 m) (hm1 : 1 ≤ m)
    (hmeet : ¬ (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty) :
    H.arakiStep (x.val + 1) (chain H e) = 0 := by
  have hK : 2 ≤ K := H.two_le
  rw [hm] at hmeet
  have hx : m < x.val + 1 := by
    by_contra hc
    push Not at hc
    apply hmeet
    refine ⟨x.val + 1, ?_⟩
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc]
    omega
  unfold KLocalLine.arakiStep
  rw [if_neg (by omega)]
  rw [sub_eq_zero]
  apply supp_comm (H.supported (x.val + 1) (by simp only [Finset.mem_Icc]; have := x.isLt; omega))
    (chain_supp H e m hm).1
  rw [Set.disjoint_left]
  intro i hi1 hi2
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hi1 hi2
  omega

end chains


section msum

variable {K : ℕ}

/-- the valid growth sequences of length `t` -/
noncomputable def Vset (K n t : ℕ) : Finset (Fin t → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun e => IsValidGrowth K (fun r => (e r).val + 1))

def snocEq (t : ℕ) (α : Type) : (Fin t → α) × α ≃ (Fin (t + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun e := (Fin.init e, e (Fin.last t))
  left_inv p := by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv e := Fin.snoc_init_self e

lemma snoc_valid_iff (H : KLocalLine n K) {t : ℕ} (ht : 1 ≤ t) (e : Fin t → Fin (n + 1 - K))
    (x : Fin (n + 1 - K)) :
    IsValidGrowth K (fun r : Fin (t + 1) =>
        ((Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1) ↔
      IsValidGrowth K (fun r => (e r).val + 1) ∧
        (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty := by
  constructor
  · exact valid_init K t _ ht e x
  · rintro ⟨hv, hmeet⟩
    obtain ⟨m, hm, _, _⟩ := valid_interval H.two_le t e hv
    apply valid_snoc K t _ ht (by have := H.two_le; omega) e x m hv hm
    rw [hm] at hmeet
    obtain ⟨v, hv'⟩ := hmeet
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc] at hv'
    omega

lemma M_step (H : KLocalLine n K) {t : ℕ} (ht : 1 ≤ t) :
    ∑ e' ∈ Vset K n (t + 1), chain H e' =
      ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j (∑ e ∈ Vset K n t, chain H e) := by
  simp only [arakiStep_sum]
  rw [Finset.sum_comm]
  have hR : ∀ e ∈ Vset K n t, ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j (chain H e) =
      ∑ x : Fin (n + 1 - K), (if (edgeSites K (x.val + 1) ∩
        growthUnion K (fun r => (e r).val + 1)).Nonempty then
          chain H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) else 0) := by
    intro e he
    rw [sum_Icc_fin]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at he
    split_ifs with hmeet
    · rw [chain_snoc]
    · obtain ⟨m, hm, _, hm1⟩ := valid_interval H.two_le t e he
      exact vanish H e x m hm hm1 hmeet
  rw [Finset.sum_congr rfl hR]
  -- the left-hand side
  unfold Vset
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq t (Fin (n + 1 - K)))
    (fun p => if IsValidGrowth K (fun r : Fin (t + 1) =>
      ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1)
        then chain H (Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : IsValidGrowth K (fun r => (e r).val + 1)
  · rw [if_pos hv]
    apply Finset.sum_congr rfl
    intro x _
    rw [snoc_valid_iff H ht e x]
    by_cases hmeet : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty
    · rw [if_pos ⟨hv, hmeet⟩, if_pos hmeet]
    · rw [if_neg (fun h => hmeet h.2), if_neg hmeet]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro x _
    rw [snoc_valid_iff H ht e x, if_neg (fun h => hv h.1)]

lemma valid_one (K : ℕ) (hK : 2 ≤ K) (x : Fin (n + 1 - K)) :
    IsValidGrowth K (fun _ : Fin 1 => x.val + 1) ↔ x.val = 0 := by
  constructor
  · intro h
    have := h.2.1 0 rfl
    simp only [edgeSites, Finset.mem_Icc] at this
    omega
  · intro hx
    refine ⟨Nat.one_pos, ?_, ?_⟩
    · intro s _
      simp only [edgeSites, Finset.mem_Icc]
      omega
    · intro s hs
      exfalso
      have := s.isLt
      omega

lemma M_base (H : KLocalLine n K) :
    ∑ e ∈ Vset K n 1, chain H e = ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j 1 := by
  have hK := H.two_le
  rw [sum_Icc_fin]
  unfold Vset
  rw [Finset.sum_filter, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1 - K))).symm
    (fun x => if IsValidGrowth K (fun _ : Fin 1 => x.val + 1)
      then chain H (fun _ : Fin 1 => x) else 0) _ (fun x => rfl)]
  apply Finset.sum_congr rfl
  intro x _
  rw [valid_one K hK x]
  have hc : chain H (fun _ : Fin 1 => x) = H.arakiStep (x.val + 1) 1 := by
    simp [chain]
  rw [hc]
  split_ifs with hx
  · rfl
  · unfold KLocalLine.arakiStep
    rw [if_neg (by omega)]
    simp

lemma M_iter (H : KLocalLine n K) : ∀ t : ℕ, 1 ≤ t →
    ∑ e ∈ Vset K n t, chain H e =
      (fun Z => ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j Z)^[t] 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst h0
      rw [M_base]
      rfl
    · rw [M_step H (by omega), ih (by omega), Function.iterate_succ_apply']

end msum


section trunc

variable {K : ℕ}

lemma W_eq_u (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) (Y : Op n) :
    ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), H.arakiStep j Y =
      H.hamPrefix u * Y - Y * (H.hamPrefix u - H.hamFirst) := by
  have hK : 2 ≤ K := H.two_le
  have hfirst : (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) =
      ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => j = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, by omega⟩
  have hstep : ∀ j, H.arakiStep j Y =
      (H.term j * Y - Y * H.term j) + (if j = 1 then Y * H.term j else 0) := by
    intro j
    unfold KLocalLine.arakiStep
    by_cases h : j = 1
    · subst h; simp
    · simp [h]
  simp only [hstep]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_filter]
  unfold KLocalLine.hamFirst KLocalLine.hamPrefix
  rw [hfirst, mul_sub, Finset.mul_sum (s := ((Finset.Icc 1 (n + 1 - K)).filter
    (fun j => j + K ≤ u + 1)).filter (fun j => j = 1))]
  abel

/-- valid growth sequences all of whose edges lie in `[u]` -/
noncomputable def VsetU (K n t u : ℕ) : Finset (Fin t → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun e => IsValidGrowth K (fun r => (e r).val + 1) ∧ ∀ s, (e s).val + K ≤ u)

lemma sum_GS_u (hK : 2 ≤ K) (t u : ℕ) (hu : u ≤ n) (F : (Fin t → Fin (n + 1 - K)) → Op n) :
    ∑ ℓ ∈ Finset.range (u + 1), ∑ e ∈ growthSeqs K n t ℓ, F e = ∑ e ∈ VsetU K n t u, F e := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_range, growthSeqs, VsetU, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ℓ, hℓ, hv, hU⟩
      refine ⟨hv, fun s => ?_⟩
      have hsub : edgeSites K ((e s).val + 1) ⊆ Finset.Icc 1 ℓ := by
        rw [← hU]
        exact Finset.subset_biUnion_of_mem (fun r => edgeSites K ((e r).val + 1)) (Finset.mem_univ s)
      have hmem : (e s).val + 1 + K - 1 ∈ edgeSites K ((e s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega
    · rintro ⟨hv, hb⟩
      obtain ⟨m, hm, hmn, hm1⟩ := valid_interval hK t e hv
      refine ⟨m, ?_, hv, hm⟩
      have : m ∈ growthUnion K (fun r => (e r).val + 1) := by rw [hm]; simp; omega
      simp only [growthUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, edgeSites,
        Finset.mem_Icc] at this
      obtain ⟨s, hs⟩ := this
      have := hb s
      omega
  · intro ℓ₁ _ ℓ₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    apply hne
    have := h1.2.symm.trans h2.2
    by_cases hz : ℓ₁ = 0
    · by_cases hz2 : ℓ₂ = 0
      · omega
      · have : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by rw [this]; simp; omega
        simp at this; omega
    · have h3 : ℓ₁ ∈ Finset.Icc 1 ℓ₂ := by rw [← this]; simp; omega
      have h4 : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by
        rw [this]; simp at h3 ⊢; omega
      simp at h3 h4
      omega

lemma snoc_bound_iff {t : ℕ} (e : Fin t → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) (u : ℕ) :
    (∀ s, ((Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) s).val + K ≤ u) ↔
      (∀ s, (e s).val + K ≤ u) ∧ x.val + K ≤ u := by
  constructor
  · intro h
    refine ⟨fun s => ?_, ?_⟩
    · have := h (Fin.castSucc s); simpa [Fin.snoc_castSucc] using this
    · have := h (Fin.last t); simpa [Fin.snoc_last] using this
  · rintro ⟨h1, h2⟩ s
    refine Fin.lastCases ?_ (fun s => ?_) s
    · simpa [Fin.snoc_last] using h2
    · simpa [Fin.snoc_castSucc] using h1 s

lemma sum_filter_fin (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → Op n) :
    ∑ j ∈ (Finset.Icc 1 N).filter P, g j = ∑ x : Fin N, if P (x.val + 1) then g (x.val + 1) else 0 := by
  rw [Finset.sum_filter, sum_Icc_fin]

lemma M_step_u (H : KLocalLine n K) (u : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ e' ∈ VsetU K n (t + 1) u, chain H e' =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
        H.arakiStep j (∑ e ∈ VsetU K n t u, chain H e) := by
  simp only [arakiStep_sum]
  rw [Finset.sum_comm]
  have hR : ∀ e ∈ VsetU K n t u,
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), H.arakiStep j (chain H e) =
      ∑ x : Fin (n + 1 - K), (if ((edgeSites K (x.val + 1) ∩
        growthUnion K (fun r => (e r).val + 1)).Nonempty ∧ x.val + K ≤ u) then
          chain H (Fin.snoc e x : Fin (t + 1) → Fin (n + 1 - K)) else 0) := by
    intro e he
    rw [sum_filter_fin]
    apply Finset.sum_congr rfl
    intro x _
    simp only [VsetU, Finset.mem_filter, Finset.mem_univ, true_and] at he
    by_cases hxu : x.val + 1 + K ≤ u + 1
    · rw [if_pos hxu]
      by_cases hmeet : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty
      · rw [if_pos ⟨hmeet, by omega⟩, chain_snoc]
      · rw [if_neg (fun h => hmeet h.1)]
        obtain ⟨m, hm, _, hm1⟩ := valid_interval H.two_le t e he.1
        exact vanish H e x m hm hm1 hmeet
    · rw [if_neg hxu, if_neg (fun h => hxu (by omega))]
  rw [Finset.sum_congr rfl hR]
  unfold VsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq t (Fin (n + 1 - K)))
    (fun p => if (IsValidGrowth K (fun r : Fin (t + 1) =>
      ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) r).val + 1) ∧
        ∀ s, ((Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) s).val + K ≤ u)
        then chain H (Fin.snoc p.1 p.2 : Fin (t + 1) → Fin (n + 1 - K)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hv : IsValidGrowth K (fun r => (e r).val + 1) ∧ ∀ s, (e s).val + K ≤ u
  · rw [if_pos hv]
    apply Finset.sum_congr rfl
    intro x _
    have hi1 := snoc_valid_iff H ht e x
    have hi2 := snoc_bound_iff e x u
    by_cases hc : (edgeSites K (x.val + 1) ∩ growthUnion K (fun r => (e r).val + 1)).Nonempty ∧
        x.val + K ≤ u
    · rw [if_pos ⟨hi1.mpr ⟨hv.1, hc.1⟩, hi2.mpr ⟨hv.2, hc.2⟩⟩, if_pos hc]
    · rw [if_neg (fun h => hc ⟨(hi1.mp h.1).2, (hi2.mp h.2).2⟩), if_neg hc]
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro x _
    have hi1 := snoc_valid_iff H ht e x
    have hi2 := snoc_bound_iff e x u
    rw [if_neg (fun h => hv ⟨(hi1.mp h.1).1, (hi2.mp h.2).1⟩)]

lemma M_base_u (H : KLocalLine n K) (u : ℕ) :
    ∑ e ∈ VsetU K n 1 u, chain H e =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1), H.arakiStep j 1 := by
  have hK := H.two_le
  rw [sum_filter_fin]
  unfold VsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (n + 1 - K))).symm
    (fun x => if (IsValidGrowth K (fun _ : Fin 1 => x.val + 1) ∧ ∀ _s : Fin 1, x.val + K ≤ u)
      then chain H (fun _ : Fin 1 => x) else 0) _ (fun x => rfl)]
  apply Finset.sum_congr rfl
  intro x _
  rw [valid_one K hK x]
  have hc : chain H (fun _ : Fin 1 => x) = H.arakiStep (x.val + 1) 1 := by
    simp [chain]
  rw [hc]
  by_cases hx : x.val = 0
  · by_cases hu : x.val + K ≤ u
    · rw [if_pos ⟨hx, fun _ => hu⟩, if_pos (by omega)]
    · rw [if_neg (fun h => hu (h.2 0)), if_neg (by omega)]
  · rw [if_neg (fun h => hx h.1)]
    have : H.arakiStep (x.val + 1) 1 = 0 := by
      unfold KLocalLine.arakiStep
      rw [if_neg (by omega)]
      simp
    rw [this]
    split_ifs <;> rfl

lemma M_iter_u (H : KLocalLine n K) (u : ℕ) : ∀ t : ℕ, 1 ≤ t →
    ∑ e ∈ VsetU K n t u, chain H e =
      (fun Z => ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
        H.arakiStep j Z)^[t] 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h0 : t = 0
    · subst h0
      rw [M_base_u]
      rfl
    · rw [M_step_u H u (by omega), ih (by omega), Function.iterate_succ_apply']

lemma key_u (H : KLocalLine n K) (u : ℕ) (hKu : K ≤ u) (hun : u ≤ n) (t : ℕ) (ht : 1 ≤ t) :
    ∑ ℓ ∈ Finset.range (u + 1), H.arakiTerm t ℓ =
      ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) •
        ((-H.hamPrefix u) ^ k * (H.hamPrefix u - H.hamFirst) ^ (t - k)) := by
  have hterm : ∀ t ℓ, H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e :=
    fun t ℓ => rfl
  simp only [hterm, ← Finset.smul_sum]
  rw [sum_GS_u H.two_le t u hun (fun e => chain H e), M_iter_u H u t ht]
  have hW : (fun Z => ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1),
      H.arakiStep j Z) = (fun Z => H.hamPrefix u * Z - Z * (H.hamPrefix u - H.hamFirst)) :=
    funext (fun Z => W_eq_u H u hKu Z)
  rw [hW, binom]
  simp only [mul_one]

end trunc


section conj

lemma binomAd (B Y : Op n) (τ : ℕ) :
    (fun Z => B * Z - Z * B)^[τ] Y =
      ∑ k ∈ Finset.range (τ + 1), ((τ.choose k : ℕ) : ℂ) • (B ^ k * Y * (-B) ^ (τ - k)) := by
  set x : Module.End ℂ (Op n) := LinearMap.mulLeft ℂ B with hx
  set y : Module.End ℂ (Op n) := LinearMap.mulRight ℂ (-B) with hy
  have hcomm : Commute x y := LinearMap.commute_mulLeft_right B (-B)
  have hxy : ∀ Z, (x + y) Z = B * Z - Z * B := by
    intro Z
    simp [hx, hy]
    abel
  have hit : ∀ m : ℕ, ((x + y) ^ m) Y = (fun Z => B * Z - Z * B)^[m] Y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, hxy, Function.iterate_succ_apply']
  rw [← hit, hcomm.add_pow, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Module.End.mul_apply, Module.End.mul_apply]
  rw [show ((τ.choose k : ℕ) : Module.End ℂ (Op n)) = ((τ.choose k : ℕ) : ℂ) • (1 : Module.End ℂ (Op n)) by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, hx, hy,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  rw [mul_assoc]

lemma scal_eq2 (β : ℝ) (t k : ℕ) (hkt : k ≤ t) :
    (k ! : ℂ)⁻¹ * (β : ℂ) ^ k * (((t - k) ! : ℂ)⁻¹ * (β : ℂ) ^ (t - k)) =
      (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) * ((t.choose k : ℕ) : ℂ) := by
  rw [Nat.cast_choose ℂ hkt]
  have h1 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((t - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t - k)
  have h3 : (t ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero t
  have hpow : (β : ℂ) ^ t = (β : ℂ) ^ k * (β : ℂ) ^ (t - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkt]
  push_cast
  rw [hpow]
  field_simp

open scoped Matrix.Norms.Operator in
lemma conj_series0 (B Y : Op n) (β : ℝ) :
    HasSum (fun τ : ℕ => ∑ k ∈ Finset.range (τ + 1),
        (((k ! : ℂ)⁻¹ • ((β : ℂ) • B) ^ k) * Y) * (((τ - k) ! : ℂ)⁻¹ • ((β : ℂ) • (-B)) ^ (τ - k)))
      (NormedSpace.exp ((β : ℂ) • B) * Y * NormedSpace.exp ((β : ℂ) • (-B))) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β : ℂ) • B)
  have h2 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((β : ℂ) • (-B))
  have hs1 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((β : ℂ) • B)
  have hs2 := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) ((β : ℂ) • (-B))
  have hs1' : Summable (fun k : ℕ => ‖((k ! : ℂ)⁻¹ • ((β : ℂ) • B) ^ k) * Y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_mul_le _ _)
      (hs1.mul_right ‖Y‖)
  have := hasSum_sum_range_mul_of_summable_norm hs1' hs2
  rw [(h1.mul_right Y).tsum_eq, h2.tsum_eq] at this
  exact this

lemma conj_series (B Y : Op n) (β : ℝ) :
    HasSum (fun τ : ℕ => (((β ^ τ / (τ ! : ℝ)) : ℝ) : ℂ) • (fun Z => B * Z - Z * B)^[τ] Y)
      (NormedSpace.exp ((β : ℂ) • B) * Y * NormedSpace.exp ((-(β : ℂ)) • B)) := by
  have h := conj_series0 B Y β
  have hB : (β : ℂ) • (-B) = (-(β : ℂ)) • B := by rw [smul_neg, neg_smul]
  rw [hB] at h
  convert h using 1
  funext τ
  rw [binomAd, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt : k ≤ τ := by simp at hk; omega
  rw [← hB, smul_pow, smul_pow]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  congr 1
  rw [← scal_eq2 β τ k hkt]
  ring

end conj


section cont

variable {K : ℕ}

lemma commChain_snoc (H : KLocalLine n K) {τ : ℕ} (i : Fin τ → Fin (n + 1 - K))
    (x : Fin (n + 1 - K)) (Y : Op n) :
    H.commChain (Fin.snoc i x : Fin (τ + 1) → Fin (n + 1 - K)) Y =
      H.term (x.val + 1) * H.commChain i Y - H.commChain i Y * H.term (x.val + 1) := by
  unfold KLocalLine.commChain
  rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma commChain_sum (H : KLocalLine n K) {τ : ℕ} (i : Fin τ → Fin (n + 1 - K)) {ι : Type}
    (s : Finset ι) (f : ι → Op n) :
    H.commChain i (∑ a ∈ s, f a) = ∑ a ∈ s, H.commChain i (f a) := by
  unfold KLocalLine.commChain
  induction (List.ofFn (fun s => (i s).val + 1)) generalizing f with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldl_cons]
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact ih (fun a => H.term j * f a - f a * H.term j)

/-- the conditions defining the continuation sequences from `[λ]` with edges inside `[u]` -/
def ContCond (K n τ lam u : ℕ) (i : Fin τ → Fin (n + 1 - K)) : Prop :=
  (∀ s, 1 ≤ (i s).val) ∧
    (∀ s : Fin τ, (edgeSites K ((i s).val + 1) ∩
        (Finset.Icc 1 lam ∪ (Finset.univ.filter (fun r : Fin τ => r < s)).biUnion
          (fun r => edgeSites K ((i r).val + 1)))).Nonempty) ∧
    (∀ s, (i s).val + K ≤ u)

noncomputable def CsetU (K n τ lam u : ℕ) : Finset (Fin τ → Fin (n + 1 - K)) :=
  Finset.univ.filter (fun i => ContCond K n τ lam u i)

lemma prior_castSucc {τ N' : ℕ} (i : Fin τ → Fin N') (x : Fin N') (r : Fin τ) :
    (Finset.univ.filter (fun r' : Fin (τ + 1) => r' < Fin.castSucc r)).biUnion
        (fun r' => edgeSites K (((Fin.snoc i x : Fin (τ + 1) → Fin N') r').val + 1)) =
      (Finset.univ.filter (fun r'' : Fin τ => r'' < r)).biUnion
        (fun r'' => edgeSites K ((i r'').val + 1)) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hv⟩
    have hq2 : q.val < τ := by
      have := Fin.lt_def.mp hq; simp at this; omega
    refine ⟨⟨q.val, hq2⟩, ?_, ?_⟩
    · rw [Fin.lt_def] at hq ⊢; simpa using hq
    · have hc : q = Fin.castSucc ⟨q.val, hq2⟩ := Fin.ext rfl
      rw [hc, Fin.snoc_castSucc] at hv
      exact hv
  · rintro ⟨q, hq, hv⟩
    refine ⟨Fin.castSucc q, ?_, ?_⟩
    · rw [Fin.lt_def] at hq ⊢; simpa using hq
    · rw [Fin.snoc_castSucc]; exact hv

lemma prior_last {τ N' : ℕ} (i : Fin τ → Fin N') (x : Fin N') :
    (Finset.univ.filter (fun r' : Fin (τ + 1) => r' < Fin.last τ)).biUnion
        (fun r' => edgeSites K (((Fin.snoc i x : Fin (τ + 1) → Fin N') r').val + 1)) =
      Finset.univ.biUnion (fun r'' : Fin τ => edgeSites K ((i r'').val + 1)) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hv⟩
    have hq2 : q.val < τ := by
      have := Fin.lt_def.mp hq; simpa using this
    refine ⟨⟨q.val, hq2⟩, ?_⟩
    have hc : q = Fin.castSucc ⟨q.val, hq2⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc] at hv
    exact hv
  · rintro ⟨q, hv⟩
    refine ⟨Fin.castSucc q, ?_, ?_⟩
    · rw [Fin.lt_def]; simp
    · rw [Fin.snoc_castSucc]; exact hv

lemma cont_snoc_iff {τ : ℕ} (lam u : ℕ) (i : Fin τ → Fin (n + 1 - K)) (x : Fin (n + 1 - K)) :
    ContCond K n (τ + 1) lam u (Fin.snoc i x : Fin (τ + 1) → Fin (n + 1 - K)) ↔
      ContCond K n τ lam u i ∧ 1 ≤ x.val ∧
        (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty ∧
        x.val + K ≤ u := by
  unfold ContCond
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun s => ?_, fun s => ?_, fun s => ?_⟩, ?_, ?_, ?_⟩
    · have := h1 (Fin.castSucc s); simpa [Fin.snoc_castSucc] using this
    · have := h2 (Fin.castSucc s)
      rw [prior_castSucc, Fin.snoc_castSucc] at this
      exact this
    · have := h3 (Fin.castSucc s); simpa [Fin.snoc_castSucc] using this
    · have := h1 (Fin.last τ); simpa [Fin.snoc_last] using this
    · have := h2 (Fin.last τ)
      rw [prior_last, Fin.snoc_last] at this
      exact this
    · have := h3 (Fin.last τ); simpa [Fin.snoc_last] using this
  · rintro ⟨⟨h1, h2, h3⟩, hx1, hx2, hx3⟩
    refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
    · refine Fin.lastCases ?_ (fun s => ?_) s
      · simpa [Fin.snoc_last] using hx1
      · simpa [Fin.snoc_castSucc] using h1 s
    · refine Fin.lastCases ?_ (fun s => ?_) s
      · rw [prior_last, Fin.snoc_last]; exact hx2
      · rw [prior_castSucc, Fin.snoc_castSucc]; exact h2 s
    · refine Fin.lastCases ?_ (fun s => ?_) s
      · simpa [Fin.snoc_last] using hx3
      · simpa [Fin.snoc_castSucc] using h3 s

lemma cunion_snoc {τ N' : ℕ} (lam : ℕ) (i : Fin τ → Fin N') (x : Fin N') :
    Finset.Icc 1 lam ∪ Finset.univ.biUnion
        (fun r : Fin (τ + 1) => edgeSites K (((Fin.snoc i x : Fin (τ + 1) → Fin N') r).val + 1)) =
      (Finset.Icc 1 lam ∪ Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1))) ∪
        edgeSites K (x.val + 1) := by
  have := union_snoc K τ N' i x
  unfold growthUnion at this
  rw [this, Finset.union_assoc]

lemma cont_interval (hK : 2 ≤ K) (lam u : ℕ) (hlam : 1 ≤ lam) : ∀ (τ : ℕ) (i : Fin τ → Fin (n + 1 - K)),
    ContCond K n τ lam u i →
      ∃ c, Finset.Icc 1 lam ∪ Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)) =
        Finset.Icc 1 c ∧ lam ≤ c ∧ (lam ≤ u → c ≤ u) := by
  intro τ
  induction τ with
  | zero =>
    intro i _
    refine ⟨lam, by simp, le_refl _, fun h => h⟩
  | succ τ ih =>
    intro i hi
    rw [← Fin.snoc_init_self i] at hi ⊢
    obtain ⟨hinit, hx1, hmeet, hxu⟩ := (cont_snoc_iff lam u (Fin.init i) (i (Fin.last τ))).mp hi
    obtain ⟨c, hc, hlc, hcu⟩ := ih (Fin.init i) hinit
    rw [cunion_snoc, hc]
    rw [hc] at hmeet
    obtain ⟨v, hv⟩ := hmeet
    simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc] at hv
    refine ⟨max c ((i (Fin.last τ)).val + 1 + K - 1), ?_, ?_, ?_⟩
    · rw [edgeSites, Icc_union _ _ _ (by omega) (by omega)]
    · omega
    · intro h; have := hcu h; omega

lemma commChain_supp (H : KLocalLine n K) (c : ℕ) :
    ∀ (l : List ℕ) (Y : Op n),
      (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K) ∧ j + K - 1 ≤ c) →
      IsSupportedOn Y (prefixSet n c) →
      IsSupportedOn (l.foldl (fun Z j => H.term j * Z - Z * H.term j) Y) (prefixSet n c) := by
  intro l
  induction l with
  | nil => intro Y _ hY; simpa using hY
  | cons j l ih =>
    intro Y hl hY
    have hj := hl j (List.mem_cons_self)
    have hHs : IsSupportedOn (H.term j) (prefixSet n c) := by
      apply supp_mono (H.supported j hj.1)
      intro v hv
      simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv ⊢
      have := Finset.mem_Icc.mp hj.1
      omega
    rw [List.foldl_cons]
    exact ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      (supp_sub (supp_mul hHs hY) (supp_mul hY hHs))

lemma B_eq (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) :
    H.hamPrefix u - H.hamFirst =
      ∑ j ∈ (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1 ∧ j ≠ 1), H.term j := by
  have hK : 2 ≤ K := H.two_le
  unfold KLocalLine.hamPrefix KLocalLine.hamFirst
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 (n + 1 - K)).filter
    (fun j => j + K ≤ u + 1)) (fun j => j ≠ 1)]
  have h1 : ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => j ≠ 1) =
      (Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1 ∧ j ≠ 1) := by
    rw [Finset.filter_filter]
  have h2 : ((Finset.Icc 1 (n + 1 - K)).filter (fun j => j + K ≤ u + 1)).filter (fun j => ¬ j ≠ 1) =
      (Finset.Icc 1 (n + 1 - K)).filter (fun j => 1 ∈ Finset.Icc j (j + K - 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, not_not]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  rw [h1, h2]
  abel

lemma ad_eq (H : KLocalLine n K) (u : ℕ) (hu : K ≤ u) (Z : Op n) :
    (H.hamPrefix u - H.hamFirst) * Z - Z * (H.hamPrefix u - H.hamFirst) =
      ∑ x : Fin (n + 1 - K), if (1 ≤ x.val ∧ x.val + K ≤ u) then
        H.term (x.val + 1) * Z - Z * H.term (x.val + 1) else 0 := by
  rw [B_eq H u hu, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, sum_filter_fin]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : 1 ≤ x.val ∧ x.val + K ≤ u
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨by omega, by omega⟩), if_neg h]

lemma cont_step (H : KLocalLine n K) (lam u : ℕ) (hlam : 1 ≤ lam) (hlu : lam ≤ u) (hu : K ≤ u)
    (Y : Op n) (hY : IsSupportedOn Y (prefixSet n lam)) (τ : ℕ) :
    ∑ i' ∈ CsetU K n (τ + 1) lam u, H.commChain i' Y =
      (H.hamPrefix u - H.hamFirst) * (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) -
        (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) * (H.hamPrefix u - H.hamFirst) := by
  have hK := H.two_le
  rw [ad_eq H u hu]
  have hsplit : ∀ x : Fin (n + 1 - K), (if (1 ≤ x.val ∧ x.val + K ≤ u) then
      H.term (x.val + 1) * (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) -
        (∑ i ∈ CsetU K n τ lam u, H.commChain i Y) * H.term (x.val + 1) else 0) =
      ∑ i ∈ CsetU K n τ lam u, (if (1 ≤ x.val ∧ x.val + K ≤ u) then
        H.term (x.val + 1) * H.commChain i Y - H.commChain i Y * H.term (x.val + 1) else 0) := by
    intro x
    split_ifs
    · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => hsplit x)]
  have hR : ∀ x : Fin (n + 1 - K), ∀ i ∈ CsetU K n τ lam u,
      (if (1 ≤ x.val ∧ x.val + K ≤ u) then
        H.term (x.val + 1) * H.commChain i Y - H.commChain i Y * H.term (x.val + 1) else 0) =
      (if (1 ≤ x.val ∧ (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty ∧
          x.val + K ≤ u) then
        H.commChain (Fin.snoc i x : Fin (τ + 1) → Fin (n + 1 - K)) Y else 0) := by
    intro x i hi
    simp only [CsetU, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hx : 1 ≤ x.val ∧ x.val + K ≤ u
    · rw [if_pos hx]
      by_cases hmeet : (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty
      · rw [if_pos ⟨hx.1, hmeet, hx.2⟩, commChain_snoc]
      · rw [if_neg (fun h => hmeet h.2.1)]
        obtain ⟨c, hc, hlc, _⟩ := cont_interval hK lam u hlam τ i hi
        rw [hc] at hmeet
        have hxc : c < x.val + 1 := by
          by_contra hcon
          push Not at hcon
          apply hmeet
          refine ⟨x.val + 1, ?_⟩
          simp only [Finset.mem_inter, edgeSites, Finset.mem_Icc]
          omega
        rw [sub_eq_zero]
        have hsupp : IsSupportedOn (H.commChain i Y) (prefixSet n c) := by
          apply commChain_supp H c _ Y
          · intro j hj
            rw [List.mem_ofFn] at hj
            obtain ⟨s, rfl⟩ := hj
            refine ⟨?_, ?_⟩
            · simp only [Finset.mem_Icc]; have := (i s).isLt; omega
            · have hsub : edgeSites K ((i s).val + 1) ⊆ Finset.Icc 1 c := by
                rw [← hc]
                intro v hv
                exact Finset.mem_union_right _
                  (Finset.subset_biUnion_of_mem (fun r => edgeSites K ((i r).val + 1))
                    (Finset.mem_univ s) hv)
              have hmem : (i s).val + 1 + K - 1 ∈ edgeSites K ((i s).val + 1) := by
                simp only [edgeSites, Finset.mem_Icc]; omega
              have := hsub hmem
              simp only [Finset.mem_Icc] at this
              omega
          · exact supp_mono hY (by
              intro v hv
              simp only [prefixSet, siteSet, Set.mem_setOf_eq] at hv ⊢
              omega)
        apply supp_comm (H.supported (x.val + 1) (by simp only [Finset.mem_Icc]; have := x.isLt; omega))
          hsupp
        rw [Set.disjoint_left]
        intro v hv1 hv2
        simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv1 hv2
        omega
    · rw [if_neg hx, if_neg (fun h => hx ⟨h.1, h.2.2⟩)]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (hR x))]
  rw [Finset.sum_comm]
  unfold CsetU
  rw [Finset.sum_filter, ← Fintype.sum_equiv (snocEq τ (Fin (n + 1 - K)))
    (fun p => if ContCond K n (τ + 1) lam u (Fin.snoc p.1 p.2 : Fin (τ + 1) → Fin (n + 1 - K))
        then H.commChain (Fin.snoc p.1 p.2 : Fin (τ + 1) → Fin (n + 1 - K)) Y else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hi := cont_snoc_iff (K := K) (n := n) lam u i
  by_cases hc : ContCond K n τ lam u i
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hc2 : 1 ≤ x.val ∧ (edgeSites K (x.val + 1) ∩ (Finset.Icc 1 lam ∪
          Finset.univ.biUnion (fun r : Fin τ => edgeSites K ((i r).val + 1)))).Nonempty ∧
          x.val + K ≤ u
    · rw [if_pos ((hi x).mpr ⟨hc, hc2⟩), if_pos hc2]
    · rw [if_neg (fun h => hc2 ((hi x).mp h).2), if_neg hc2]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hc ((hi x).mp h).1)]

lemma cont_iter (H : KLocalLine n K) (lam u : ℕ) (hlam : 1 ≤ lam) (hlu : lam ≤ u) (hu : K ≤ u)
    (Y : Op n) (hY : IsSupportedOn Y (prefixSet n lam)) : ∀ τ : ℕ,
    ∑ i ∈ CsetU K n τ lam u, H.commChain i Y =
      (fun Z => (H.hamPrefix u - H.hamFirst) * Z - Z * (H.hamPrefix u - H.hamFirst))^[τ] Y := by
  intro τ
  induction τ with
  | zero =>
    have : CsetU K n 0 lam u = Finset.univ := by
      ext i; simp [CsetU, ContCond]
    rw [this]
    simp [KLocalLine.commChain]
  | succ τ ih =>
    rw [cont_step H lam u hlam hlu hu Y hY τ, ih, Function.iterate_succ_apply']

end cont


section misc

variable {K : ℕ}

lemma cont_split (hK : 2 ≤ K) (τ lam u : ℕ) (hlam : 1 ≤ lam) (hlu : lam ≤ u)
    (F : (Fin τ → Fin (n + 1 - K)) → Op n) :
    ∑ i ∈ CsetU K n τ lam u, F i =
      ∑ ℓ ∈ Finset.Icc lam u, ∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, F i := by
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_Icc, CsetU, KLocalLine.contSeqs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hi
      obtain ⟨c, hc, hlc, hcu⟩ := cont_interval hK lam u hlam τ i hi
      exact ⟨c, ⟨hlc, hcu hlu⟩, hi.1, hi.2.1, hc⟩
    · rintro ⟨ℓ, ⟨_, hℓu⟩, h1, h2, h3⟩
      refine ⟨h1, h2, fun s => ?_⟩
      have hsub : edgeSites K ((i s).val + 1) ⊆ Finset.Icc 1 ℓ := by
        rw [← h3]
        intro v hv
        exact Finset.mem_union_right _
          (Finset.subset_biUnion_of_mem (fun r => edgeSites K ((i r).val + 1))
            (Finset.mem_univ s) hv)
      have hmem : (i s).val + 1 + K - 1 ∈ edgeSites K ((i s).val + 1) := by
        simp only [edgeSites, Finset.mem_Icc]; omega
      have := hsub hmem
      simp only [Finset.mem_Icc] at this
      omega
  · intro ℓ₁ h1 ℓ₂ h2 hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [KLocalLine.contSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    apply hne
    have := hi1.2.2.symm.trans hi2.2.2
    simp only [Finset.coe_Icc, Set.mem_Icc] at h1 h2
    have h3 : ℓ₁ ∈ Finset.Icc 1 ℓ₂ := by rw [← this]; simp; omega
    have h4 : ℓ₂ ∈ Finset.Icc 1 ℓ₁ := by rw [this]; simp; omega
    simp at h3 h4
    omega

/-- the subalgebra of operators supported on `S` -/
def suppSub (S : Set (Fin n)) : Subalgebra ℂ (Op n) where
  carrier := {X | IsSupportedOn X S}
  mul_mem' := fun ha hb => supp_mul ha hb
  one_mem' := supp_one S
  add_mem' := fun ha hb => supp_add ha hb
  zero_mem' := supp_zero S
  algebraMap_mem' := fun c => by
    show IsSupportedOn (algebraMap ℂ (Op n) c) S
    rw [Algebra.algebraMap_eq_smul_one]
    exact supp_smul c (supp_one S)

lemma supp_exp (S : Set (Fin n)) (X : Op n) (hX : IsSupportedOn X S) :
    IsSupportedOn (NormedSpace.exp X) S := by
  have hclosed : IsClosed ((suppSub S : Subalgebra ℂ (Op n)) : Set (Op n)) :=
    (Subalgebra.toSubmodule (suppSub S)).closed_of_finiteDimensional
  exact NormedSpace.exp_mem (R := ℂ) (s := suppSub S) hclosed hX

lemma hamPrefix_supp (H : KLocalLine n K) (m : ℕ) :
    IsSupportedOn (H.hamPrefix m) (prefixSet n m) := by
  unfold KLocalLine.hamPrefix
  apply supp_sum
  intro j hj
  rw [Finset.mem_filter] at hj
  apply supp_mono (H.supported j hj.1)
  intro v hv
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv ⊢
  have := Finset.mem_Icc.mp hj.1
  omega

lemma hamFirst_supp (H : KLocalLine n K) (m : ℕ) (hm : K ≤ m) :
    IsSupportedOn H.hamFirst (prefixSet n m) := by
  unfold KLocalLine.hamFirst
  apply supp_sum
  intro j hj
  rw [Finset.mem_filter] at hj
  apply supp_mono (H.supported j hj.1)
  intro v hv
  simp only [siteSet, prefixSet, Set.mem_setOf_eq, Finset.mem_Icc] at hv hj ⊢
  omega

lemma arakiM_inv_eq (H : KLocalLine n K) (β : ℝ) (m : ℕ) :
    (H.arakiM β m)⁻¹ = NormedSpace.exp (-((-((-β : ℝ) : ℂ)) • (H.hamPrefix m - H.hamFirst))) *
      NormedSpace.exp (-((-(β : ℂ)) • H.hamPrefix m)) := by
  unfold KLocalLine.arakiM expNeg
  rw [Matrix.mul_inv_rev, Matrix.exp_neg, Matrix.exp_neg]

lemma arakiM_inv_supp (H : KLocalLine n K) (β : ℝ) (m : ℕ) (hm : K ≤ m) :
    IsSupportedOn (H.arakiM β m)⁻¹ (prefixSet n m) := by
  rw [arakiM_inv_eq]
  have hA := hamPrefix_supp H m
  have hB := supp_sub hA (hamFirst_supp H m hm)
  have hneg : ∀ X : Op n, IsSupportedOn X (prefixSet n m) → IsSupportedOn (-X) (prefixSet n m) := by
    intro X hX
    have := supp_smul (-1 : ℂ) hX
    rwa [neg_one_smul] at this
  apply supp_mul
  · exact supp_exp _ _ (hneg _ (supp_smul _ hB))
  · exact supp_exp _ _ (hneg _ (supp_smul _ hA))

lemma arakiTerm_supp (H : KLocalLine n K) (t ℓ : ℕ) :
    IsSupportedOn (H.arakiTerm t ℓ) (prefixSet n ℓ) := by
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm]
  apply supp_sum
  intro e he
  simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  exact supp_smul _ (chain_supp H e ℓ he.2).1

lemma shellTerm_supp (H : KLocalLine n K) (β : ℝ) (m t ℓ : ℕ) (hm : K ≤ m) (hmℓ : m ≤ ℓ) :
    IsSupportedOn (H.shellTerm β m t ℓ) (prefixSet n ℓ) := by
  unfold KLocalLine.shellTerm
  apply supp_mul _ (arakiTerm_supp H t ℓ)
  apply supp_mono (arakiM_inv_supp H β m hm)
  intro v hv
  simp only [siteSet, prefixSet, Set.mem_setOf_eq] at hv ⊢
  omega

lemma arakiTerm_small (H : KLocalLine n K) (m t ℓ : ℕ) (ht : t < (m + K - 1) / K)
    (hℓ : m < ℓ) : H.arakiTerm t ℓ = 0 := by
  have hK := H.two_le
  have hGS : growthSeqs K n t ℓ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hcard : (Finset.Icc 1 ℓ).card ≤ t * K := by
      rw [← he.2]
      unfold growthUnion
      calc _ ≤ ∑ s : Fin t, (edgeSites K ((e s).val + 1)).card := Finset.card_biUnion_le
        _ = ∑ _s : Fin t, K := by
            apply Finset.sum_congr rfl; intro s _
            simp only [edgeSites, Nat.card_Icc]; omega
        _ = t * K := by simp
    simp at hcard
    have h1 : (t + 1) * K ≤ m + K - 1 := (Nat.le_div_iff_mul_le (by omega : 0 < K)).mp ht
    have e1 : (t + 1) * K = t * K + K := by ring
    rw [e1] at h1
    generalize t * K = P at h1 hcard
    omega
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm, hGS, Finset.sum_empty]

lemma part1 (H : KLocalLine n K) (β : ℝ) (m : ℕ) :
    expNeg (-β) (H.hamPrefix m - H.hamFirst) * (H.arakiM β m)⁻¹ * expNeg β (H.hamPrefix m) = 1 := by
  unfold KLocalLine.arakiM
  have h1 : IsUnit (expNeg β (H.hamPrefix m)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  have h2 : IsUnit (expNeg (-β) (H.hamPrefix m - H.hamFirst)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _)
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h2, Matrix.one_mul,
    Matrix.nonsing_inv_mul _ h1]

end misc


section norms

variable {K : ℕ}

open scoped Matrix.Norms.Operator in
lemma commChain_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) :
    ∀ (l : List ℕ) (Y : Op n), (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K)) →
      ‖l.foldl (fun Z j => H.term j * Z - Z * H.term j) Y‖ ≤ (2 * h) ^ l.length * ‖Y‖ := by
  intro l
  induction l with
  | nil => intro Y _; simp
  | cons j l ih =>
    intro Y hl
    rw [List.foldl_cons, List.length_cons, pow_succ]
    have hj := hh j (hl j List.mem_cons_self)
    have h1 : ‖H.term j * Y - Y * H.term j‖ ≤ 2 * h * ‖Y‖ := by
      calc ‖H.term j * Y - Y * H.term j‖ ≤ ‖H.term j * Y‖ + ‖Y * H.term j‖ := norm_sub_le _ _
        _ ≤ ‖H.term j‖ * ‖Y‖ + ‖Y‖ * ‖H.term j‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ h * ‖Y‖ + ‖Y‖ * h := by
            gcongr
        _ = 2 * h * ‖Y‖ := by ring
    calc _ ≤ (2 * h) ^ l.length * ‖H.term j * Y - Y * H.term j‖ :=
          ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      _ ≤ (2 * h) ^ l.length * (2 * h * ‖Y‖) := by gcongr
      _ = (2 * h) ^ l.length * (2 * h) * ‖Y‖ := by ring

open scoped Matrix.Norms.Operator in
lemma chain_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) :
    ∀ (l : List ℕ) (Y : Op n), (∀ j ∈ l, j ∈ Finset.Icc 1 (n + 1 - K)) →
      ‖l.foldl (fun Z j => H.arakiStep j Z) Y‖ ≤ (2 * h) ^ l.length * ‖Y‖ := by
  intro l
  induction l with
  | nil => intro Y _; simp
  | cons j l ih =>
    intro Y hl
    rw [List.foldl_cons, List.length_cons, pow_succ]
    have hj := hh j (hl j List.mem_cons_self)
    have h1 : ‖H.arakiStep j Y‖ ≤ 2 * h * ‖Y‖ := by
      unfold KLocalLine.arakiStep
      split_ifs with hj1
      · subst hj1
        calc ‖H.term 1 * Y‖ ≤ ‖H.term 1‖ * ‖Y‖ := norm_mul_le _ _
          _ ≤ h * ‖Y‖ := by gcongr
          _ ≤ 2 * h * ‖Y‖ := by nlinarith [norm_nonneg Y]
      · calc ‖H.term j * Y - Y * H.term j‖ ≤ ‖H.term j * Y‖ + ‖Y * H.term j‖ := norm_sub_le _ _
          _ ≤ ‖H.term j‖ * ‖Y‖ + ‖Y‖ * ‖H.term j‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ h * ‖Y‖ + ‖Y‖ * h := by gcongr
          _ = 2 * h * ‖Y‖ := by ring
    calc _ ≤ (2 * h) ^ l.length * ‖H.arakiStep j Y‖ :=
          ih _ (fun j' hj' => hl j' (List.mem_cons_of_mem _ hj'))
      _ ≤ (2 * h) ^ l.length * (2 * h * ‖Y‖) := by gcongr
      _ = (2 * h) ^ l.length * (2 * h) * ‖Y‖ := by ring

open scoped Matrix.Norms.Operator in
lemma arakiTerm_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) (t ℓ : ℕ) :
    ‖H.arakiTerm t ℓ‖ ≤ ((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖) := by
  have hterm : H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e := rfl
  rw [hterm]
  calc ‖∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • chain H e‖
      ≤ ∑ e ∈ growthSeqs K n t ℓ, ‖((-1 : ℂ) ^ t) • chain H e‖ := norm_sum_le _ _
    _ ≤ ∑ _e ∈ growthSeqs K n t ℓ, (2 * h) ^ t * ‖(1 : Op n)‖ := by
        apply Finset.sum_le_sum
        intro e _
        rw [norm_smul]
        simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
        have := chain_norm H h h0 hh (List.ofFn (fun s => (e s).val + 1)) 1 (by
          intro j hj
          rw [List.mem_ofFn] at hj
          obtain ⟨s, rfl⟩ := hj
          simp only [Finset.mem_Icc]; have := (e s).isLt; omega)
        simpa [chain, List.length_ofFn] using this
    _ = (growthSeqs K n t ℓ).card * ((2 * h) ^ t * ‖(1 : Op n)‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖) := by
        gcongr
        have : (growthSeqs K n t ℓ).card ≤ (n + 1 - K) ^ t := by
          calc (growthSeqs K n t ℓ).card ≤ (Finset.univ : Finset (Fin t → Fin (n + 1 - K))).card :=
                Finset.card_le_univ _
            _ = (n + 1 - K) ^ t := by simp
        exact_mod_cast this

end norms


section final

variable {K : ℕ}

open scoped Matrix.Norms.Operator in
lemma shellComm_norm (H : KLocalLine n K) (h : ℝ) (h0 : 0 ≤ h)
    (hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h) (β : ℝ) (m t τ ℓ : ℕ) :
    ‖H.shellComm β m t τ ℓ‖ ≤ ((ℓ + 1 : ℕ) : ℝ) * ((((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
      (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
  unfold KLocalLine.shellComm
  have hS : ∀ lam, ‖H.shellTerm β m t lam‖ ≤
      ‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)) := by
    intro lam
    unfold KLocalLine.shellTerm
    calc _ ≤ ‖(H.arakiM β m)⁻¹‖ * ‖H.arakiTerm t lam‖ := norm_mul_le _ _
      _ ≤ _ := by gcongr; exact arakiTerm_norm H h h0 hh t lam
  have hC : ∀ lam, ‖∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, H.commChain i (H.shellTerm β m t lam)‖ ≤
      (((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
        (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖))) := by
    intro lam
    calc _ ≤ ∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, ‖H.commChain i (H.shellTerm β m t lam)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i ∈ KLocalLine.contSeqs K n τ lam ℓ, (2 * h) ^ τ *
            (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖))) := by
          apply Finset.sum_le_sum
          intro i _
          have := commChain_norm H h h0 hh (List.ofFn (fun s => (i s).val + 1))
            (H.shellTerm β m t lam) (by
              intro j hj
              rw [List.mem_ofFn] at hj
              obtain ⟨s, rfl⟩ := hj
              simp only [Finset.mem_Icc]; have := (i s).isLt; omega)
          rw [List.length_ofFn] at this
          calc _ ≤ _ := this
            _ ≤ _ := by gcongr; exact hS lam
      _ = (KLocalLine.contSeqs K n τ lam ℓ).card * ((2 * h) ^ τ *
            (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((n + 1 - K : ℕ) : ℝ) ^ τ * ((2 * h) ^ τ *
            (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
          gcongr
          have : (KLocalLine.contSeqs K n τ lam ℓ).card ≤ (n + 1 - K) ^ τ := by
            calc _ ≤ (Finset.univ : Finset (Fin τ → Fin (n + 1 - K))).card := Finset.card_le_univ _
              _ = (n + 1 - K) ^ τ := by simp
          exact_mod_cast this
      _ = _ := by ring
  calc _ ≤ ∑ lam ∈ Finset.Icc (m + 1) ℓ,
        ‖∑ i ∈ KLocalLine.contSeqs K n τ lam ℓ, H.commChain i (H.shellTerm β m t lam)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _lam ∈ Finset.Icc (m + 1) ℓ, (((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
        (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖))) :=
        Finset.sum_le_sum (fun lam _ => hC lam)
    _ = (Finset.Icc (m + 1) ℓ).card * ((((n + 1 - K : ℕ) : ℝ) ^ τ * (2 * h) ^ τ) *
        (‖(H.arakiM β m)⁻¹‖ * (((n + 1 - K : ℕ) : ℝ) ^ t * ((2 * h) ^ t * ‖(1 : Op n)‖)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        have : (Finset.Icc (m + 1) ℓ).card ≤ ℓ + 1 := by simp; omega
        exact_mod_cast this

open scoped Matrix.Norms.Operator in
lemma g_summable (H : KLocalLine n K) (β : ℝ) (m ℓ : ℕ) :
    Summable (fun p : ℕ × ℕ => if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ else 0) := by
  set h : ℝ := ∑ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ with hdef
  have h0 : 0 ≤ h := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hh : ∀ j ∈ Finset.Icc 1 (n + 1 - K), ‖H.term j‖ ≤ h := fun j hj =>
    Finset.single_le_sum (f := fun j => ‖H.term j‖) (fun _ _ => norm_nonneg _) hj
  set N : ℝ := ((n + 1 - K : ℕ) : ℝ) with hN
  set a : ℝ := |β| * (N * (2 * h)) with ha
  set C : ℝ := ((ℓ + 1 : ℕ) : ℝ) * (‖(H.arakiM β m)⁻¹‖ * ‖(1 : Op n)‖) with hCdef
  have hsum : Summable (fun p : ℕ × ℕ => C * ((a ^ p.1 / (p.1)!) * (a ^ p.2 / (p.2)!))) := by
    apply Summable.mul_left
    exact (Real.summable_pow_div_factorial a).mul_of_nonneg (Real.summable_pow_div_factorial a)
      (fun k => by positivity) (fun k => by positivity)
  refine Summable.of_norm_bounded hsum (fun p => ?_)
  split_ifs
  · rw [← algebraMap_smul ℂ, norm_smul]
    have hn := shellComm_norm H h h0 hh β m p.1 p.2 ℓ
    have e1 : ‖(algebraMap ℝ ℂ) (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ))‖ =
        |β| ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ) := by
      rw [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < (p.1)! * (p.2)!)]
    rw [e1]
    have hN0 : 0 ≤ N := by positivity
    calc |β| ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ) * ‖H.shellComm β m p.1 p.2 ℓ‖
        ≤ |β| ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ) * (((ℓ + 1 : ℕ) : ℝ) * ((N ^ p.2 * (2 * h) ^ p.2) *
            (‖(H.arakiM β m)⁻¹‖ * (N ^ p.1 * ((2 * h) ^ p.1 * ‖(1 : Op n)‖))))) := by
          gcongr
      _ = C * ((a ^ p.1 / (p.1)!) * (a ^ p.2 / (p.2)!)) := by
          rw [hCdef, ha, mul_pow, mul_pow, mul_pow, mul_pow, pow_add]
          field_simp
          ring
  · simp only [norm_zero]
    positivity

lemma iter_zero (B : Op n) (τ : ℕ) : (fun Z => B * Z - Z * B)^[τ] 0 = 0 := by
  induction τ with
  | zero => rfl
  | succ τ ih => rw [Function.iterate_succ_apply', ih]; simp

lemma claim (H : KLocalLine n K) (β : ℝ) (m u : ℕ) (hKm : K ≤ m) (hmu : m ≤ u) (hun : u ≤ n) :
    expNeg (-β) (H.hamPrefix u - H.hamFirst) * (H.arakiM β m)⁻¹ * expNeg β (H.hamPrefix u) =
      1 + ∑ ℓ ∈ Finset.Icc (m + 1) u, H.quasiTerm β m ℓ := by
  have hK := H.two_le
  set B := H.hamPrefix u - H.hamFirst with hB
  set M := H.arakiM β m with hMdef
  have hMu : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _))
  -- the truncated Araki expansions
  have ser : ∀ v, K ≤ v → v ≤ n → HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), H.arakiTerm t ℓ))
      (expNeg β (H.hamPrefix v) * expNeg (-β) (H.hamPrefix v - H.hamFirst)) := by
    intro v hv1 hv2
    have hS := exp_prod_series' (H.hamPrefix v) (H.hamPrefix v - H.hamFirst) β
    simp only [term_eq] at hS
    have hE : expNeg β (H.hamPrefix v) * expNeg (-β) (H.hamPrefix v - H.hamFirst) =
        NormedSpace.exp ((-(β : ℂ)) • H.hamPrefix v) *
          NormedSpace.exp ((β : ℂ) • (H.hamPrefix v - H.hamFirst)) := by
      unfold expNeg
      congr 3
      push_cast
      ring
    rw [hE]
    have hf : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (v + 1), H.arakiTerm t ℓ)) =
        (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ k ∈ Finset.range (t + 1),
          ((t.choose k : ℕ) : ℂ) • ((-H.hamPrefix v) ^ k * (H.hamPrefix v - H.hamFirst) ^ (t - k))) := by
      funext t
      by_cases ht : t = 0
      · subst ht; simp
      · rw [if_neg ht, key_u H v hv1 hv2 t (by omega)]
    rw [hf]
    exact hS
  have hdiff : HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      ∑ ℓ ∈ Finset.Icc (m + 1) u, H.arakiTerm t ℓ)
      (expNeg β (H.hamPrefix u) * expNeg (-β) B - M) := by
    have h1 := (ser u (le_trans hKm hmu) hun).sub (ser m hKm (le_trans hmu hun))
    have hfun : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        ∑ ℓ ∈ Finset.Icc (m + 1) u, H.arakiTerm t ℓ) = (fun t : ℕ =>
        (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (u + 1), H.arakiTerm t ℓ) -
        (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          (if t = 0 then 1 else ∑ ℓ ∈ Finset.range (m + 1), H.arakiTerm t ℓ)) := by
      funext t
      rw [← smul_sub]
      congr 1
      by_cases ht : t = 0
      · subst ht
        simp only [eq_self_iff_true, if_true, sub_self]
        apply Finset.sum_eq_zero
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        exact arakiTerm_small H m 0 ℓ (Nat.div_pos (by omega) (by omega)) (by omega)
      · rw [if_neg ht, if_neg ht]
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le (m + 1)) (by omega : m + 1 ≤ u + 1)]
        rw [← Finset.Ico_add_one_right_eq_Icc]
        abel
    rw [hfun]
    exact h1
  have hT4 : HasSum (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
      ∑ ℓ ∈ Finset.Icc (m + 1) u, H.shellTerm β m t ℓ)
      (M⁻¹ * (expNeg β (H.hamPrefix u) * expNeg (-β) B) - 1) := by
    have h1 := hdiff.mul_left M⁻¹
    have hfun : (fun t : ℕ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        ∑ ℓ ∈ Finset.Icc (m + 1) u, H.shellTerm β m t ℓ) =
        (fun t : ℕ => M⁻¹ * ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          ∑ ℓ ∈ Finset.Icc (m + 1) u, H.arakiTerm t ℓ)) := by
      funext t
      rw [mul_smul_comm, Finset.mul_sum]
      rfl
    have hval : M⁻¹ * (expNeg β (H.hamPrefix u) * expNeg (-β) B) - 1 =
        M⁻¹ * (expNeg β (H.hamPrefix u) * expNeg (-β) B - M) := by
      rw [mul_sub, Matrix.nonsing_inv_mul _ hMu]
    rw [hfun, hval]
    exact h1
  set E2 := expNeg (-β) B with hE2def
  have hE2 : E2 = NormedSpace.exp ((β : ℂ) • B) := by
    rw [hE2def]; unfold expNeg; congr 2; push_cast; ring
  set E2i := NormedSpace.exp ((-(β : ℂ)) • B) with hE2i
  have hE2E2i : E2 * E2i = 1 := by
    rw [hE2, hE2i, neg_smul, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp _))
  have hT5 := (hT4.mul_left E2).mul_right E2i
  have hX : E2 * M⁻¹ * expNeg β (H.hamPrefix u) - 1 =
      E2 * (M⁻¹ * (expNeg β (H.hamPrefix u) * E2) - 1) * E2i := by
    rw [mul_sub, sub_mul, mul_one, hE2E2i]
    congr 1
    simp only [Matrix.mul_assoc, hE2E2i, Matrix.mul_one]
  let f : ℕ × ℕ → Op n := fun p => (((β ^ p.1 / (p.1 ! : ℝ)) : ℝ) : ℂ) •
    (((β ^ p.2 / (p.2 ! : ℝ)) : ℝ) : ℂ) •
      ∑ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[p.2] (H.shellTerm β m p.1 ℓ)
  have hfiber : ∀ t : ℕ, HasSum (fun τ => f (t, τ))
      (E2 * ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (m + 1) u, H.shellTerm β m t ℓ) * E2i) := by
    intro t
    have hc : ∀ ℓ, HasSum (fun τ => (((β ^ τ / (τ ! : ℝ)) : ℝ) : ℂ) •
        (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ)) (E2 * H.shellTerm β m t ℓ * E2i) := by
      intro ℓ
      rw [hE2, hE2i]
      exact conj_series B _ β
    have hs := hasSum_sum (s := Finset.Icc (m + 1) u) (fun ℓ _ => hc ℓ)
    have hs2 := hs.const_smul ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ))
    have hval : E2 * ((((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) • ∑ ℓ ∈ Finset.Icc (m + 1) u,
        H.shellTerm β m t ℓ) * E2i = (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
          ∑ ℓ ∈ Finset.Icc (m + 1) u, E2 * H.shellTerm β m t ℓ * E2i := by
      rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    have hfun : (fun τ => f (t, τ)) = (fun τ => (((β ^ t / (t ! : ℝ)) : ℝ) : ℂ) •
        ∑ ℓ ∈ Finset.Icc (m + 1) u, (((β ^ τ / (τ ! : ℝ)) : ℝ) : ℂ) •
          (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ)) := by
      funext τ
      simp only [f]
      rw [Finset.smul_sum]
    rw [hval, hfun]
    exact hs2
  have hfg : ∀ p : ℕ × ℕ, f p = ∑ ℓ'' ∈ Finset.Icc (m + 1) u,
      (if (m + K - 1) / K ≤ p.1 then
        (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) := by
    intro p
    obtain ⟨t, τ⟩ := p
    simp only [f]
    have hreorg : ∑ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ) =
        ∑ ℓ'' ∈ Finset.Icc (m + 1) u, H.shellComm β m t τ ℓ'' := by
      have h1 : ∀ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ) =
          ∑ ℓ'' ∈ Finset.Icc ℓ u, ∑ i ∈ KLocalLine.contSeqs K n τ ℓ ℓ'',
            H.commChain i (H.shellTerm β m t ℓ) := by
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        rw [← cont_iter H ℓ u (by omega) hℓ.2 (le_trans hKm hmu) _
          (shellTerm_supp H β m t ℓ hKm (by omega)) τ]
        exact cont_split hK τ ℓ u (by omega) hℓ.2 _
      rw [Finset.sum_congr rfl h1]
      unfold KLocalLine.shellComm
      apply Finset.sum_comm'
      intro x y
      simp only [Finset.mem_Icc]
      omega
    by_cases ht : (m + K - 1) / K ≤ t
    · rw [hreorg, Finset.smul_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro ℓ'' _
      rw [if_pos ht, smul_smul, ← algebraMap_smul ℂ (β ^ (t + τ) / ((t)! * (τ)! : ℝ))]
      congr 1
      rw [Complex.coe_algebraMap]
      push_cast
      rw [pow_add]
      field_simp
    · have hz : ∀ ℓ ∈ Finset.Icc (m + 1) u, (fun Z => B * Z - Z * B)^[τ] (H.shellTerm β m t ℓ) = 0 := by
        intro ℓ hℓ
        simp only [Finset.mem_Icc] at hℓ
        have : H.shellTerm β m t ℓ = 0 := by
          unfold KLocalLine.shellTerm
          rw [arakiTerm_small H m t ℓ (by omega) (by omega), mul_zero]
        rw [this, iter_zero]
      rw [Finset.sum_congr rfl hz]
      simp only [Finset.sum_const_zero, smul_zero, if_neg ht]
  have hgs : ∀ ℓ'' : ℕ, Summable (fun p : ℕ × ℕ => if (m + K - 1) / K ≤ p.1 then
      (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) :=
    fun ℓ'' => g_summable H β m ℓ''
  have hfs : Summable f := by
    have : f = fun p => ∑ ℓ'' ∈ Finset.Icc (m + 1) u, (if (m + K - 1) / K ≤ p.1 then
        (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) := funext hfg
    rw [this]
    exact summable_sum (fun ℓ'' _ => hgs ℓ'')
  have hS := hfs.hasSum.prod_fiberwise hfiber
  have huniq := hS.unique hT5
  have key : E2 * M⁻¹ * expNeg β (H.hamPrefix u) - 1 =
      ∑ ℓ ∈ Finset.Icc (m + 1) u, H.quasiTerm β m ℓ := by
    rw [hX, ← huniq, show (∑' p, f p) = ∑' p, ∑ ℓ'' ∈ Finset.Icc (m + 1) u,
        (if (m + K - 1) / K ≤ p.1 then
          (β ^ (p.1 + p.2) / ((p.1)! * (p.2)! : ℝ)) • H.shellComm β m p.1 p.2 ℓ'' else 0) from
        congrArg tsum (funext hfg), Summable.tsum_finsetSum (fun ℓ'' _ => hgs ℓ'')]
    rfl
  rw [← key]
  abel

end final

end L82Aux

/-- **Lemma 9.1 (Closed form of the quasilocal terms).** arXiv:2602.13386v2, Lemma 9.1, p. 25.

Let `H`, `β ≥ 1/2`, `0 < γ < 1`, `c_γ = K(5 + log(1/γ))`, `m = ⌈exp(2 c_γ β)⌉` and `M` be as in
Lemma 8.6, and let `F_ℓ` be the quasilocal terms of Lemmas 8.4 and 8.6 (`quasiTerm`). With
`H_{[1,ℓ]} = ∑_{j=1}^{ℓ-K+1} H_j` and `X^{(ℓ)} = e^{β(H_{[1,ℓ]} - H₁)} M^{-1} e^{-βH_{[1,ℓ]}}`:
`X^{(m)} = I`, and `F_ℓ = X^{(ℓ)} - X^{(ℓ-1)} ⊗ I` for every `m < ℓ ≤ n`.

**Formalization Note.** `X^{(ℓ-1)}` is supported in `[ℓ-1]` and is written as an operator on the
whole chain, so `X^{(ℓ-1)} ⊗ I` is `X^{(ℓ-1)}`. -/
theorem solution (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) (γ : ℝ)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    expNeg (-β) (H.hamPrefix ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ -
          H.hamFirst) *
        (H.arakiM β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)⁻¹ *
        expNeg β (H.hamPrefix ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊) = 1 ∧
    ∀ ℓ ∈ Finset.Icc (⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ + 1) n,
      H.quasiTerm β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ ℓ =
        expNeg (-β) (H.hamPrefix ℓ - H.hamFirst) *
            (H.arakiM β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)⁻¹ *
            expNeg β (H.hamPrefix ℓ) -
          expNeg (-β) (H.hamPrefix (ℓ - 1) - H.hamFirst) *
            (H.arakiM β ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊)⁻¹ *
            expNeg β (H.hamPrefix (ℓ - 1)) := by
  set m := ⌈Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)⌉₊ with hm
  have hK := H.two_le
  have hKm : K ≤ m := by
    have hL : 0 ≤ Real.log (1 / γ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hγ0]
      linarith
    have hx : (K : ℝ) ≤ 2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith [mul_nonneg hK0 hL]
    have h1 := Real.add_one_le_exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β)
    have h2 := Nat.le_ceil (Real.exp (2 * ((K : ℝ) * (5 + Real.log (1 / γ))) * β))
    have h3 : (K : ℝ) ≤ (m : ℝ) := by rw [hm]; linarith
    exact_mod_cast h3
  refine ⟨L82Aux.part1 H β m, fun ℓ hℓ => ?_⟩
  simp only [Finset.mem_Icc] at hℓ
  have c1 := L82Aux.claim H β m ℓ hKm (by omega) hℓ.2
  have c2 := L82Aux.claim H β m (ℓ - 1) hKm (by omega) (by omega)
  rw [c1, c2]
  have hsplit : ∑ ℓ' ∈ Finset.Icc (m + 1) ℓ, H.quasiTerm β m ℓ' =
      ∑ ℓ' ∈ Finset.Icc (m + 1) (ℓ - 1), H.quasiTerm β m ℓ' + H.quasiTerm β m ℓ := by
    have hl : ℓ = (ℓ - 1) + 1 := by omega
    conv_lhs => rw [hl]
    rw [Finset.sum_Icc_succ_top (by omega : m + 1 ≤ ℓ - 1 + 1)]
    rw [← hl]
  rw [hsplit]
  abel
