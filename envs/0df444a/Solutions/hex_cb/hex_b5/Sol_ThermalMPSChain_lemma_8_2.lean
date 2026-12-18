-- Prove2me | solution 1 for ThermalMPSChain.lemma_8_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:49:21.966114+00:00
-- url     : https://prove2.me/submissions/d26fbee0-2e6d-46af-bdde-0777779a74b1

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

end L82Aux

/-- **Lemma 8.2 (Locality of the Araki expansional).** arXiv:2602.13386v2, Lemma 8.2, p. 20.

For a geometrically `K`-local Hamiltonian `H` on `n ≥ 1` qubits, `H₁` the terms that contain the
first site, and `β ≥ 1/2`:
`e^{-βH} e^{β(H-H₁)} = I + ∑_{t=1}^∞ (β^t/t!) ∑_{ℓ=0}^n E_{t,ℓ}`, where each `E_{t,ℓ}` is supported
on `[ℓ]` and `‖E_{t,ℓ}‖ ≤ 2^t P^{(K)}_{t,ℓ}`.

**Formalization Note.** Stated for the explicit `E_{t,ℓ}` of the proof (`arakiTerm`: the sum over
the valid growth sets with union `[ℓ]` of the unrolled recurrence), which implies the existential
statement. The series over `t ≥ 1` is a `HasSum` (index `t` is the paper's `t + 1`). -/
theorem solution (n K : ℕ) (hn : 1 ≤ n) (H : KLocalLine n K) (β : ℝ) (hβ : 1 / 2 ≤ β) :
    (∀ t, 1 ≤ t → ∀ ℓ ≤ n,
      IsSupportedOn (H.arakiTerm t ℓ) (prefixSet n ℓ) ∧
        opNorm (H.arakiTerm t ℓ) ≤ 2 ^ t * (growthCount K n t ℓ : ℝ)) ∧
    HasSum (fun t : ℕ => (β ^ (t + 1) / ((t + 1)! : ℝ)) •
        ∑ ℓ ∈ Finset.range (n + 1), H.arakiTerm (t + 1) ℓ)
      (H.araki β - 1) := by
  have hK := H.two_le
  have hsmulnorm : ∀ (c : ℂ) (X : Op n), opNorm (c • X) = ‖c‖ * opNorm X := by
    intro c X; unfold opNorm; rw [map_smul, norm_smul]
  have hterm : ∀ t ℓ, H.arakiTerm t ℓ = ∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • L82Aux.chain H e :=
    fun t ℓ => rfl
  refine ⟨fun t ht ℓ hℓ => ?_, ?_⟩
  · rw [hterm]
    have hb : ∀ e ∈ growthSeqs K n t ℓ, IsSupportedOn (L82Aux.chain H e) (prefixSet n ℓ) ∧
        opNorm (L82Aux.chain H e) ≤ 2 ^ t := by
      intro e he
      simp only [growthSeqs, Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact L82Aux.chain_supp H e ℓ he.2
    refine ⟨L82Aux.supp_sum _ _ (fun e he => L82Aux.supp_smul _ (hb e he).1), ?_⟩
    calc opNorm (∑ e ∈ growthSeqs K n t ℓ, ((-1 : ℂ) ^ t) • L82Aux.chain H e)
        ≤ ∑ e ∈ growthSeqs K n t ℓ, opNorm (((-1 : ℂ) ^ t) • L82Aux.chain H e) :=
          L82Aux.opNorm_sum_le _ _
      _ ≤ ∑ _e ∈ growthSeqs K n t ℓ, (2 : ℝ) ^ t := by
          apply Finset.sum_le_sum
          intro e he
          rw [hsmulnorm]
          simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact (hb e he).2
      _ = 2 ^ t * (growthCount K n t ℓ : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, growthCount]
          ring
  · have key : ∀ t, 1 ≤ t → ∑ ℓ ∈ Finset.range (n + 1), H.arakiTerm t ℓ =
        ∑ k ∈ Finset.range (t + 1), ((t.choose k : ℕ) : ℂ) • ((-H.ham) ^ k * H.hamRest ^ (t - k)) := by
      intro t ht
      simp only [hterm, ← Finset.smul_sum]
      rw [L82Aux.sum_GS hK t (fun e => L82Aux.chain H e)]
      have hV : (Finset.univ.filter (fun e : Fin t → Fin (n + 1 - K) =>
          IsValidGrowth K (fun r => (e r).val + 1))) = L82Aux.Vset K n t := rfl
      rw [hV, L82Aux.M_iter H t ht]
      have hW : (fun Z => ∑ j ∈ Finset.Icc 1 (n + 1 - K), H.arakiStep j Z) =
          (fun Z => H.ham * Z - Z * H.hamRest) := funext (fun Z => L82Aux.W_eq H Z)
      rw [hW, L82Aux.binom]
      simp only [mul_one]
    have hS := L82Aux.exp_prod_series' H.ham H.hamRest β
    simp only [L82Aux.term_eq] at hS
    have hshift := (hasSum_nat_add_iff' 1).mpr hS
    have hf : (fun t : ℕ => (β ^ (t + 1) / ((t + 1)! : ℝ)) •
        ∑ ℓ ∈ Finset.range (n + 1), H.arakiTerm (t + 1) ℓ) =
        (fun t : ℕ => (((β ^ (t + 1) / ((t + 1)! : ℝ)) : ℝ) : ℂ) •
          ∑ k ∈ Finset.range (t + 1 + 1), (((t + 1).choose k : ℕ) : ℂ) •
            ((-H.ham) ^ k * H.hamRest ^ (t + 1 - k))) := by
      funext t
      rw [key (t + 1) (by omega), ← algebraMap_smul ℂ]
      rfl
    have h0 : (∑ i ∈ Finset.range 1, (((β ^ i / (i ! : ℝ)) : ℝ) : ℂ) •
        ∑ k ∈ Finset.range (i + 1), ((i.choose k : ℕ) : ℂ) • ((-H.ham) ^ k * H.hamRest ^ (i - k))) = 1 := by
      simp
    rw [h0] at hshift
    have hv : H.araki β - 1 =
        NormedSpace.exp ((-(β : ℂ)) • H.ham) * NormedSpace.exp ((β : ℂ) • H.hamRest) - 1 := by
      show NormedSpace.exp ((-(β : ℂ)) • H.ham) * NormedSpace.exp ((-((-β : ℝ) : ℂ)) • H.hamRest) - 1 = _
      congr 4
      push_cast
      ring
    rw [hf, hv]
    exact hshift
