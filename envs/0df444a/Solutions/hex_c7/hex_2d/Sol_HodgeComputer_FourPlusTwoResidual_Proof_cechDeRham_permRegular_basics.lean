-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_permRegular_basics
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:02:25.797334+00:00
-- url     : https://prove2.me/submissions/a46c71d7-3d6a-47ae-b361-305ed2e835bd

import Definitions.hex_43.hex_14.Def_HodgeComputerFormal_CechDeRham_PermRegular_Core

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeComputer.CechDeRham

universe u

section PermRegularBasicsProof

variable {A : Type u} [CommRing A]

lemma powIdeal_mono_subset {c : ℕ} (t : Fin c → A) {S T : Finset (Fin c)} (hST : S ⊆ T)
    (n : Fin c → ℕ) : powIdeal t S n ≤ powIdeal t T n :=
  Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))

lemma powIdeal_mono_exp {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) {n m : Fin c → ℕ}
    (hnm : ∀ j ∈ S, m j ≤ n j) : powIdeal t S n ≤ powIdeal t S m := by
  rw [powIdeal, Ideal.span_le]
  rintro _ ⟨j, hj, rfl⟩
  have hmem : t j ^ m j ∈ powIdeal t S m := Ideal.subset_span ⟨j, hj, rfl⟩
  have hdvd : t j ^ m j ∣ t j ^ n j := pow_dvd_pow (t j) (hnm j hj)
  obtain ⟨r, hr⟩ := hdvd
  change t j ^ n j ∈ powIdeal t S m
  rw [hr, mul_comm]
  exact Ideal.mul_mem_left _ r hmem

lemma powIdeal_congr {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) {n m : Fin c → ℕ}
    (h : ∀ j ∈ S, n j = m j) : powIdeal t S n = powIdeal t S m := by
  unfold powIdeal
  congr 1
  exact Set.image_congr fun j hj => by rw [h j hj]

lemma powIdeal_insert {c : ℕ} (t : Fin c → A) (j : Fin c) (S : Finset (Fin c)) (n : Fin c → ℕ) :
    powIdeal t (insert j S) n =
      Ideal.span (insert (t j ^ n j) ((fun k => t k ^ n k) '' (S : Set (Fin c)))) := by
  unfold powIdeal
  rw [Finset.coe_insert, Set.image_insert_eq]

lemma mem_powIdeal_insert_iff {c : ℕ} (t : Fin c → A) (j : Fin c) (S : Finset (Fin c))
    (n : Fin c → ℕ) (x : A) :
    x ∈ powIdeal t (insert j S) n ↔ ∃ a : A, ∃ r ∈ powIdeal t S n, x = a * t j ^ n j + r := by
  rw [powIdeal_insert, Ideal.mem_span_insert']
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, x + a * t j ^ n j, ha, ?_⟩
    ring
  · rintro ⟨a, r, hr, rfl⟩
    refine ⟨-a, ?_⟩
    have : a * t j ^ n j + r + -a * t j ^ n j = r := by ring
    rw [this]
    exact hr

lemma mem_powIdeal_erase_iff {c : ℕ} (t : Fin c → A) {S : Finset (Fin c)} {j : Fin c}
    (hj : j ∈ S) (n : Fin c → ℕ) (x : A) :
    x ∈ powIdeal t S n ↔
      ∃ a : A, ∃ r ∈ powIdeal t (S.erase j) n, x = a * t j ^ n j + r := by
  have hS : insert j (S.erase j) = S := Finset.insert_erase hj
  conv_lhs => rw [← hS]
  exact mem_powIdeal_insert_iff t j (S.erase j) n x

lemma powIdeal_eq_top_of_zero {c : ℕ} (t : Fin c → A) (S : Finset (Fin c)) (n : Fin c → ℕ)
    {j : Fin c} (hj : j ∈ S) (hn : n j = 0) : powIdeal t S n = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h : t j ^ n j ∈ powIdeal t S n := Ideal.subset_span ⟨j, hj, rfl⟩
  rwa [hn, pow_zero] at h

/-- Key regularity lemma: if `t` is permutably regular, then for any `i ∉ S` and ANY exponent
tuple `n : Fin c → ℕ`, multiplication by `t i` is injective modulo `powIdeal t S n`. -/
lemma IsPermRegular.mul_mem_powIdeal {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t) :
    ∀ (M : ℕ) (S : Finset (Fin c)) (i : Fin c), i ∉ S →
      ∀ (n : Fin c → ℕ), (∑ j ∈ S, n j) ≤ M →
        ∀ x : A, t i * x ∈ powIdeal t S n → x ∈ powIdeal t S n := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro S i hi n hsum x hx
    by_cases hzero : ∃ j ∈ S, n j = 0
    · obtain ⟨j, hj, hnj⟩ := hzero
      rw [powIdeal_eq_top_of_zero t S n hj hnj]
      trivial
    · push Not at hzero
      by_cases hgt : ∃ j ∈ S, 2 ≤ n j
      · obtain ⟨j, hj, hnj⟩ := hgt
        set k := n j - 1 with hk_def
        have hk_pos : 1 ≤ k := by omega
        have hk_succ : k + 1 = n j := by omega
        set S' := S.erase j
        have hiS' : i ∉ S' := fun h => hi (Finset.mem_of_mem_erase h)
        have hjS' : j ∉ S' := Finset.notMem_erase j S
        let n₁ : Fin c → ℕ := Function.update n j 1
        let n₂ : Fin c → ℕ := Function.update n j k
        have hsum_split : ∑ r ∈ S, n r = n j + ∑ r ∈ S', n r := by
          rw [← Finset.add_sum_erase S n hj]
        have hsum_n₁ : ∑ r ∈ S, n₁ r < M := by
          have h1 : ∑ r ∈ S, n₁ r = n₁ j + ∑ r ∈ S', n₁ r := by
            rw [← Finset.add_sum_erase S n₁ hj]
          have h2 : ∑ r ∈ S', n₁ r = ∑ r ∈ S', n r :=
            Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) 1 n
          rw [h1, h2]
          dsimp only [n₁]
          rw [Function.update_self]
          omega
        have hsum_S' : ∑ r ∈ S', n r < M := by omega
        have hsum_n₂ : ∑ r ∈ S, n₂ r < M := by
          have h1 : ∑ r ∈ S, n₂ r = n₂ j + ∑ r ∈ S', n₂ r := by
            rw [← Finset.add_sum_erase S n₂ hj]
          have h2 : ∑ r ∈ S', n₂ r = ∑ r ∈ S', n r :=
            Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) k n
          rw [h1, h2]
          dsimp only [n₂]
          rw [Function.update_self]
          omega
        -- Step 1: `t i * x ∈ powIdeal t S n ≤ powIdeal t S n₁`, so `x ∈ powIdeal t S n₁`.
        have hx₁ : x ∈ powIdeal t S n₁ := by
          refine ih (∑ r ∈ S, n₁ r) hsum_n₁ S i hi n₁ (le_refl _) x ?_
          exact powIdeal_mono_exp t S (fun r hr => by
            by_cases hrj : r = j
            · subst hrj; simp only [n₁, Function.update_self]; omega
            · simp only [n₁, Function.update_of_ne hrj]; exact le_refl _) hx
        rw [mem_powIdeal_erase_iff t hj n₁] at hx₁
        obtain ⟨y, s, hs, rfl⟩ := hx₁
        simp only [n₁, Function.update_self, pow_one] at hs hx ⊢
        have hs' : s ∈ powIdeal t S' n := by
          rwa [powIdeal_congr t S' (fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) 1 n)] at hs
        -- Step 2: `t i * (y * t j) ∈ powIdeal t S n`.
        have htis : t i * s ∈ powIdeal t S n :=
          powIdeal_mono_subset t (Finset.erase_subset j S) n (Ideal.mul_mem_left _ (t i) hs')
        have htiy_tj : t i * (y * t j) ∈ powIdeal t S n := by
          have hsub : t i * (y * t j + s) - t i * s = t i * (y * t j) := by ring
          rw [← hsub]
          exact Ideal.sub_mem _ hx htis
        -- Step 3: write `t i * (y * t j) = a' * t j ^ (k + 1) + r'` and cancel `t j` mod `S'`.
        rw [mem_powIdeal_erase_iff t hj n] at htiy_tj
        obtain ⟨a', r', hr', heq⟩ := htiy_tj
        have hdiv : t j * (t i * y - a' * t j ^ k) ∈ powIdeal t S' n := by
          have hrew : t j * (t i * y - a' * t j ^ k) = r' := by
            have h1 : t i * (y * t j) = t j * (t i * y) := by ring
            have h2 : a' * t j ^ n j = t j * (a' * t j ^ k) := by
              rw [← hk_succ, pow_succ]; ring
            rw [h1, h2] at heq
            linear_combination heq
          rw [hrew]
          exact hr'
        have hcancel : t i * y - a' * t j ^ k ∈ powIdeal t S' n :=
          ih (∑ r ∈ S', n r) hsum_S' S' j hjS' n (le_refl _) _ hdiv
        -- Step 4: `t i * y ∈ powIdeal t S n₂`, so by IH `y ∈ powIdeal t S n₂`.
        have htiy₂ : t i * y ∈ powIdeal t S n₂ := by
          rw [mem_powIdeal_erase_iff t hj n₂]
          refine ⟨a', t i * y - a' * t j ^ k, ?_, ?_⟩
          · rw [powIdeal_congr t S' (fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) k n)]
            exact hcancel
          · simp only [n₂, Function.update_self]; ring
        have hy₂ : y ∈ powIdeal t S n₂ :=
          ih (∑ r ∈ S, n₂ r) hsum_n₂ S i hi n₂ (le_refl _) y htiy₂
        -- Step 5: multiply `y ∈ powIdeal t S n₂` by `t j` to get `y * t j ∈ powIdeal t S n`.
        rw [mem_powIdeal_erase_iff t hj n₂] at hy₂
        obtain ⟨b, u, hu, rfl⟩ := hy₂
        simp only [n₂, Function.update_self] at hu ⊢
        have hu' : u ∈ powIdeal t S' n := by
          rwa [powIdeal_congr t S' (fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) k n)] at hu
        have hbtj : b * t j ^ k * t j ∈ powIdeal t S n := by
          have h1 : b * t j ^ k * t j = b * t j ^ n j := by rw [← hk_succ, pow_succ]; ring
          rw [h1]
          exact Ideal.mul_mem_left _ b (Ideal.subset_span ⟨j, hj, rfl⟩)
        have hutj : u * t j ∈ powIdeal t S n :=
          powIdeal_mono_subset t (Finset.erase_subset j S) n (Ideal.mul_mem_right (t j) _ hu')
        have hsS : s ∈ powIdeal t S n := powIdeal_mono_subset t (Finset.erase_subset j S) n hs'
        have htot : (b * t j ^ k + u) * t j + s = b * t j ^ k * t j + u * t j + s := by ring
        rw [htot]
        exact Ideal.add_mem _ (Ideal.add_mem _ hbtj hutj) hsS
      · push Not at hgt
        have h1 : ∀ j ∈ S, n j = 1 := fun j hj => by
          have hpos := hzero j hj
          have hle := hgt j hj
          omega
        have hId : powIdeal t S n = Ideal.span (t '' (S : Set (Fin c))) := by
          unfold powIdeal
          congr 1
          exact Set.image_congr fun j hj => by rw [h1 j hj, pow_one]
        rw [hId] at hx ⊢
        exact hreg S i hi x hx

lemma IsPermRegular.pow_mul_mem_powIdeal {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (S : Finset (Fin c)) (i : Fin c) (hi : i ∉ S) (n : Fin c → ℕ) (e : ℕ) (x : A)
    (hx : t i ^ e * x ∈ powIdeal t S n) : x ∈ powIdeal t S n := by
  induction e with
  | zero => simpa using hx
  | succ k ih =>
    apply ih
    apply hreg.mul_mem_powIdeal (∑ j ∈ S, n j) S i hi n (le_refl _)
    have hrew : t i * (t i ^ k * x) = t i ^ (k + 1) * x := by rw [pow_succ]; ring
    rwa [hrew]

/-- Cancelling a single power `t j ^ e` from `powIdeal t S (update n j (e + n j))` (5 lines!). -/
lemma IsPermRegular.cancel_pow_in_powIdeal {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (S : Finset (Fin c)) {j : Fin c} (hj : j ∈ S) (e : ℕ) (n : Fin c → ℕ) (x : A)
    (hx : t j ^ e * x ∈ powIdeal t S (Function.update n j (e + n j))) :
    x ∈ powIdeal t S n := by
  rw [mem_powIdeal_erase_iff t hj] at hx
  obtain ⟨b, r, hr, heq⟩ := hx
  simp only [Function.update_self] at heq
  have hr' : r ∈ powIdeal t (S.erase j) n := by
    rwa [powIdeal_congr t (S.erase j) (fun k hk =>
      Function.update_of_ne (Finset.ne_of_mem_erase hk) (e + n j) n)] at hr
  have hdiv : t j ^ e * (x - b * t j ^ n j) ∈ powIdeal t (S.erase j) n := by
    have h1 : t j ^ e * (x - b * t j ^ n j) = r := by
      rw [pow_add] at heq
      linear_combination heq
    rw [h1]
    exact hr'
  have hsub := hreg.pow_mul_mem_powIdeal (S.erase j) j (Finset.notMem_erase j S) n e _ hdiv
  have hmem1 : x - b * t j ^ n j ∈ powIdeal t S n :=
    powIdeal_mono_subset t (Finset.erase_subset j S) n hsub
  have hmem2 : b * t j ^ n j ∈ powIdeal t S n :=
    Ideal.mul_mem_left _ b (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hx_eq : x = (x - b * t j ^ n j) + b * t j ^ n j := by ring
  rw [hx_eq]
  exact Ideal.add_mem _ hmem1 hmem2

/-- Cancelling a product `∏ j ∈ T, t j ^ e j` for any `T ⊆ S`! -/
lemma IsPermRegular.cancel_prod_in_powIdeal {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (S T : Finset (Fin c)) (hTS : T ⊆ S) (e n : Fin c → ℕ) :
    ∀ x : A,
      (∏ j ∈ T, t j ^ e j) * x ∈ powIdeal t S (fun j => if j ∈ T then e j + n j else n j) →
      x ∈ powIdeal t S n := by
  induction T using Finset.induction_on with
  | empty =>
    intro x hx
    simpa using hx
  | insert a T' ha ih =>
    intro x hx
    have haS : a ∈ S := hTS (Finset.mem_insert_self a T')
    have hT'S : T' ⊆ S := (Finset.subset_insert a T').trans hTS
    apply ih hT'S
    let n' : Fin c → ℕ := fun j => if j ∈ T' then e j + n j else n j
    apply hreg.cancel_pow_in_powIdeal S haS (e a) n' ((∏ j ∈ T', t j ^ e j) * x)
    have hprod : t a ^ e a * ((∏ j ∈ T', t j ^ e j) * x) =
        (∏ j ∈ insert a T', t j ^ e j) * x := by
      rw [Finset.prod_insert ha, mul_assoc]
    rw [hprod]
    have hfn : Function.update n' a (e a + n' a) =
        (fun j => if j ∈ insert a T' then e j + n j else n j) := by
      funext j
      by_cases hja : j = a
      · subst hja
        simp only [Function.update_self, Finset.mem_insert_self, ite_true, n', ha, ite_false]
      · simp only [Function.update_of_ne hja, Finset.mem_insert, hja, false_or, n']
    rwa [hfn]

/-- Permutable regularity is preserved under localization away from ANY element `x : A`
(no regularity assumption on `x` required!). -/
lemma IsPermRegular.localization_away {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (x : A) (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away x B] :
    IsPermRegular B (algebraMap A B ∘ t) := by
  classical
  intro S i hi y hy
  obtain ⟨m, a, hya⟩ := IsLocalization.Away.surj x y
  -- Express `algebraMap (t i) * y` as a finite `B`-linear combination of `algebraMap (t j)` (`j ∈ S`):
  have hmem : algebraMap A B (t i) * y ∈ Ideal.span (Finset.image (algebraMap A B ∘ t) S : Set B) := by
    simpa [Finset.coe_image] using hy
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨coeff, hsupp, hsum⟩ := hmem
  -- Clear denominators of all `coeff b` simultaneously!
  have hclear : ∀ b : B, ∃ (k : ℕ) (r : A), coeff b * algebraMap A B x ^ k = algebraMap A B r :=
    fun b => IsLocalization.Away.surj x (coeff b)
  choose kfun rfun hkfun using hclear
  let M : ℕ := (Finset.image (algebraMap A B ∘ t) S).sup kfun
  -- Lift each `b ∈ image (algebraMap ∘ t) S` to a `j ∈ S` and multiply `hsum` by `x ^ (M + m)`:
  have hmul_sum :
      algebraMap A B (t i * (x ^ M * a)) =
        ∑ b ∈ Finset.image (algebraMap A B ∘ t) S,
          algebraMap A B (rfun b * x ^ (M - kfun b) * x ^ m) * b := by
    have hL : algebraMap A B (t i * (x ^ M * a)) =
        (algebraMap A B (t i) * y) * (algebraMap A B x ^ M * algebraMap A B x ^ m) := by
      rw [map_mul, map_mul, map_pow, ← hya]
      ring
    rw [hL, ← hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hkle : kfun b ≤ M := Finset.le_sup hb
    have hpow : algebraMap A B x ^ M =
        algebraMap A B x ^ kfun b * algebraMap A B x ^ (M - kfun b) := by
      rw [← pow_add, Nat.add_sub_cancel' hkle]
    rw [smul_eq_mul, map_mul, map_mul, map_pow, map_pow]
    calc coeff b * b * (algebraMap A B x ^ M * algebraMap A B x ^ m)
        = (coeff b * algebraMap A B x ^ kfun b) * algebraMap A B x ^ (M - kfun b) *
            algebraMap A B x ^ m * b := by rw [hpow]; ring
      _ = algebraMap A B (rfun b) * algebraMap A B x ^ (M - kfun b) *
            algebraMap A B x ^ m * b := by rw [hkfun b]
  -- Pick a preimage `j ∈ S` for each `b ∈ image (algebraMap ∘ t) S`:
  have hRHS_lift : ∃ s_el : A, s_el ∈ Ideal.span (t '' (S : Set (Fin c))) ∧
      ∑ b ∈ Finset.image (algebraMap A B ∘ t) S,
        algebraMap A B (rfun b * x ^ (M - kfun b) * x ^ m) * b = algebraMap A B s_el := by
    classical
    let pre : B → Fin c := fun b =>
      if h : ∃ j ∈ S, algebraMap A B (t j) = b then h.choose else i
    refine ⟨∑ b ∈ Finset.image (algebraMap A B ∘ t) S,
        (rfun b * x ^ (M - kfun b) * x ^ m) * t (pre b), ?_, ?_⟩
    · refine Ideal.sum_mem _ fun b hb => ?_
      have hex : ∃ j ∈ S, algebraMap A B (t j) = b := by
        simpa [Finset.mem_image] using hb
      have hpre_mem : pre b ∈ S := by
        dsimp only [pre]
        rw [dif_pos hex]
        exact hex.choose_spec.1
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨pre b, hpre_mem, rfl⟩)
    · rw [map_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hex : ∃ j ∈ S, algebraMap A B (t j) = b := by
        simpa [Finset.mem_image] using hb
      conv_rhs => rw [map_mul]
      congr 1
      dsimp only [pre]
      rw [dif_pos hex]
      exact hex.choose_spec.2.symm
  obtain ⟨s_el, hs_mem, hs_eq⟩ := hRHS_lift
  rw [hs_eq] at hmul_sum
  obtain ⟨r, hr⟩ := IsLocalization.Away.exists_of_eq x hmul_sum
  have hti_mem : t i * (x ^ (r + M) * a) ∈ Ideal.span (t '' (S : Set (Fin c))) := by
    have hrew : t i * (x ^ (r + M) * a) = x ^ r * s_el := by
      rw [pow_add]
      linear_combination hr
    rw [hrew]
    exact Ideal.mul_mem_left _ (x ^ r) hs_mem
  have ha_mem : x ^ (r + M) * a ∈ Ideal.span (t '' (S : Set (Fin c))) :=
    hreg S i hi _ hti_mem
  have hy_eq : y = algebraMap A B (x ^ (r + M) * a) * IsLocalization.Away.invSelf x ^ (r + M + m) := by
    have hu : algebraMap A B x * IsLocalization.Away.invSelf x = 1 :=
      IsLocalization.Away.mul_invSelf x
    have hupow : ∀ d : ℕ, algebraMap A B x ^ d * IsLocalization.Away.invSelf x ^ d = 1 := fun d => by
      rw [← mul_pow, hu, one_pow]
    rw [map_mul, map_pow, ← hya, pow_add (algebraMap A B x) r M,
        pow_add (IsLocalization.Away.invSelf x) (r + M) m,
        pow_add (IsLocalization.Away.invSelf x) r M]
    calc y = y * (algebraMap A B x ^ m * IsLocalization.Away.invSelf x ^ m) *
              (algebraMap A B x ^ (r + M) * IsLocalization.Away.invSelf x ^ (r + M)) := by
            rw [hupow m, hupow (r + M), mul_one, mul_one]
      _ = (algebraMap A B x ^ r * algebraMap A B x ^ M) * (y * algebraMap A B x ^ m) *
            (IsLocalization.Away.invSelf x ^ r * IsLocalization.Away.invSelf x ^ M *
              IsLocalization.Away.invSelf x ^ m) := by
            rw [pow_add (algebraMap A B x) r M, pow_add (IsLocalization.Away.invSelf x) r M]; ring
  rw [hy_eq]
  -- Push `ha_mem` along `algebraMap A B`:
  have hmap : algebraMap A B (x ^ (r + M) * a) ∈ Ideal.span ((algebraMap A B ∘ t) '' (S : Set (Fin c))) := by
    have hsub : Ideal.map (algebraMap A B) (Ideal.span (t '' (S : Set (Fin c)))) =
        Ideal.span ((algebraMap A B ∘ t) '' (S : Set (Fin c))) := by
      rw [Ideal.map_span, Set.image_image]
      rfl
    rw [← hsub]
    exact Ideal.mem_map_of_mem (algebraMap A B) ha_mem
  exact Ideal.mul_mem_right _ _ hmap

/-- Restriction of a permutable regular sequence along an injection `f : Fin d ↪ Fin c`. -/
lemma IsPermRegular.comp_emb {c d : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (f : Fin d ↪ Fin c) : IsPermRegular A (t ∘ f) := by
  intro S i hi x hx
  have hhi : f i ∉ S.map f := by
    simpa [Finset.mem_map] using hi
  have himg : (t ∘ f) '' (S : Set (Fin d)) = t '' ((S.map f : Finset (Fin c)) : Set (Fin c)) := by
    rw [Finset.coe_map, Set.image_image]
    rfl
  rw [himg] at hx ⊢
  exact hreg (S.map f) (f i) hhi x hx

/-! ### Localizations `LocSub A t S`, `LocFull A t`, and `localCohomMod A t` -/

theorem mkMod_eq_zero_iff {c : ℕ} {t : Fin c → A} (hreg : IsPermRegular A t)
    (a : A) (α : Fin c → ℕ) :
    mkMod t a α = 0 ↔ a ∈ powIdeal t Finset.univ (fun i => α i + 1) := by
  unfold mkMod
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hmem
    -- Express `mkFrac t a α ∈ ⨆ i, range (locSubMap (univ.erase i))` as a finite sum `∑ i, locSubMap (y i)`.
    have hsup : localCohomSub A t =
        (Finset.univ : Finset (Fin c)).sup (fun i =>
          LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) := by
      simp [localCohomSub, Finset.sup_eq_iSup]
    rw [hsup] at hmem
    have hex : ∃ y : ∀ i : Fin c, LocSub A t (Finset.univ.erase i),
        mkFrac t a α = ∑ i : Fin c, locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) := by
      have hgen : ∀ (F : Finset (Fin c)) (z : LocFull A t),
          z ∈ F.sup (fun i =>
            LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) →
          ∃ y : ∀ i : Fin c, LocSub A t (Finset.univ.erase i),
            z = ∑ i ∈ F, locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          intro z hz
          simp only [Finset.sup_empty, Submodule.mem_bot] at hz
          exact ⟨fun _ => 0, by simp [hz]⟩
        | insert i₀ F' hi₀ ih =>
          intro z hz
          rw [Finset.sup_insert, Submodule.mem_sup] at hz
          obtain ⟨u, ⟨y₀, hy₀⟩, v, hv, rfl⟩ := hz
          obtain ⟨y', hy'⟩ := ih v hv
          classical
          refine ⟨fun i => if h : i = i₀ then h ▸ y₀ else y' i, ?_⟩
          rw [Finset.sum_insert hi₀]
          dsimp only
          change locSubMap t (Finset.subset_univ (Finset.univ.erase i₀)) y₀ = u at hy₀
          rw [dif_pos rfl, hy', hy₀]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hj)
          rw [dif_neg hne]
      exact hgen Finset.univ (mkFrac t a α) hmem
    obtain ⟨y, hy⟩ := hex
    -- Clear denominators of each `y i` in `LocSub A t (univ.erase i)`:
    have hclear : ∀ i : Fin c, ∃ (m : ℕ) (b : A),
        y i * algebraMap A (LocSub A t (Finset.univ.erase i)) (prodSub t (Finset.univ.erase i)) ^ m =
          algebraMap A (LocSub A t (Finset.univ.erase i)) b :=
      fun i => IsLocalization.Away.surj (prodSub t (Finset.univ.erase i)) (y i)
    choose mfun bfun hclear_eq using hclear
    let M : ℕ := max (Finset.univ.sup mfun) (Finset.univ.sup (fun j => α j + 1))
    -- Multiply `hy` by `algebraMap (prodT t) ^ M`:
    have hmul := congrArg (· * algebraMap A (LocFull A t) (prodT t) ^ M) hy
    -- Simplify LHS: `mkFrac t a α * prodT ^ M = algebraMap (a * ∏ j, t j ^ (M - (α j + 1)))`
    have hLHS : mkFrac t a α * algebraMap A (LocFull A t) (prodT t) ^ M =
        algebraMap A (LocFull A t) (a * ∏ j : Fin c, t j ^ (M - (α j + 1))) := by
      unfold mkFrac
      rw [prodT_eq, map_prod, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib, map_mul, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hle : α j + 1 ≤ M :=
        le_trans (Finset.le_sup (f := fun k => α k + 1) (Finset.mem_univ j)) (le_max_right _ _)
      have hsplit : algebraMap A (LocFull A t) (t j) ^ M =
          algebraMap A (LocFull A t) (t j) ^ (α j + 1) *
            algebraMap A (LocFull A t) (t j) ^ (M - (α j + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hsplit, ← mul_assoc, ← mul_pow, invT_mul_algebraMap, one_pow, one_mul, map_pow]
    -- Simplify each RHS summand `i`: divisible by `t i ^ M`!
    have hRHS_term : ∀ i : Fin c,
        locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) *
          algebraMap A (LocFull A t) (prodT t) ^ M =
        algebraMap A (LocFull A t)
          (t i ^ M * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i))) := by
      intro i
      have hprod_split : prodT t = t i * prodSub t (Finset.univ.erase i) :=
        (Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)).symm
      have hmle : mfun i ≤ M := le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_left _ _)
      have hMsplit : prodSub t (Finset.univ.erase i) ^ M =
          prodSub t (Finset.univ.erase i) ^ mfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i) := by
        rw [← pow_add, Nat.add_sub_cancel' hmle]
      have hmap_clear :
          locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) *
            algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ mfun i =
          algebraMap A (LocFull A t) (bfun i) := by
        rw [← locSubMap_algebraMap t (Finset.subset_univ (Finset.univ.erase i)), ← map_pow,
            ← map_mul, hclear_eq i, locSubMap_algebraMap]
      have hMsplit' : algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ M =
          algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ mfun i *
            algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ (M - mfun i) := by
        rw [← pow_add, Nat.add_sub_cancel' hmle]
      rw [hprod_split, map_mul, mul_pow, hMsplit', map_mul, map_mul, map_pow, map_pow]
      calc locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) *
              (algebraMap A (LocFull A t) (t i) ^ M *
                (algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ mfun i *
                  algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ (M - mfun i)))
          = algebraMap A (LocFull A t) (t i) ^ M *
              ((locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) *
                algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ mfun i) *
                algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ (M - mfun i)) := by
              ring
        _ = algebraMap A (LocFull A t) (t i) ^ M *
              (algebraMap A (LocFull A t) (bfun i) *
                algebraMap A (LocFull A t) (prodSub t (Finset.univ.erase i)) ^ (M - mfun i)) := by
              rw [hmap_clear]
    rw [hLHS, Finset.sum_mul] at hmul
    have hRHS : (∑ i : Fin c, locSubMap t (Finset.subset_univ (Finset.univ.erase i)) (y i) *
          algebraMap A (LocFull A t) (prodT t) ^ M) =
        algebraMap A (LocFull A t)
          (∑ i : Fin c, t i ^ M * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hRHS_term i
    rw [hRHS] at hmul
    obtain ⟨r, hr⟩ := IsLocalization.Away.exists_of_eq (prodT t) hmul
    -- Rewrite `prodT t ^ r * (a * ∏ j, t j ^ (M - (α j + 1)))` as `(∏ j, t j ^ e j) * a`:
    let e : Fin c → ℕ := fun j => r + (M - (α j + 1))
    have hmem_big : (∏ j : Fin c, t j ^ e j) * a ∈
        powIdeal t Finset.univ (fun j => e j + (α j + 1)) := by
      have hLHS_ring : (∏ j : Fin c, t j ^ e j) * a =
          prodT t ^ r * (a * ∏ j : Fin c, t j ^ (M - (α j + 1))) := by
        rw [prodT_eq, ← Finset.prod_pow, mul_comm a, ← mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun j _ => pow_add (t j) r (M - (α j + 1))
      rw [hLHS_ring, hr, Finset.mul_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      have hle : α i + 1 ≤ M :=
        le_trans (Finset.le_sup (f := fun j => α j + 1) (Finset.mem_univ i)) (le_max_right _ _)
      have hexp : e i + (α i + 1) = r + M := by dsimp only [e]; omega
      have hti_dvd : t i ^ (e i + (α i + 1)) ∣ prodT t ^ r * t i ^ M := by
        rw [hexp, pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem t (Finset.mem_univ i)) r) (dvd_refl _)
      obtain ⟨q, hq⟩ := hti_dvd
      have hterm : prodT t ^ r * (t i ^ M * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i))) =
          (q * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i))) * t i ^ (e i + (α i + 1)) := by
        calc prodT t ^ r * (t i ^ M * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i)))
            = (prodT t ^ r * t i ^ M) * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i)) := by ring
          _ = (t i ^ (e i + (α i + 1)) * q) * (bfun i * prodSub t (Finset.univ.erase i) ^ (M - mfun i)) := by rw [hq]
          _ = _ := by ring
      rw [hterm]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, Finset.mem_univ i, rfl⟩)
    -- Cancel `∏ j, t j ^ e j` via `cancel_prod_in_powIdeal`!
    have hmem_cond : (∏ j ∈ Finset.univ, t j ^ e j) * a ∈
        powIdeal t Finset.univ (fun j => if j ∈ (Finset.univ : Finset (Fin c)) then e j + (α j + 1) else α j + 1) := by
      simpa using hmem_big
    exact hreg.cancel_prod_in_powIdeal Finset.univ Finset.univ (Finset.Subset.refl _) e (fun j => α j + 1) a hmem_cond
  · intro ha
    rw [powIdeal] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, -, rfl⟩
      have h1 : t i ^ (α i + 1) = 1 * t i ^ (α i + 1) := (one_mul _).symm
      change mkFrac t (t i ^ (α i + 1)) α ∈ localCohomSub A t
      rw [h1]
      exact le_iSup
        (fun j : Fin c => LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
        i (mkFrac_mem_range_erase t 1 α i)
    · rw [mkFrac_zero_num]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [mkFrac_add]
      exact Submodule.add_mem _ hu hv
    · intro r u _ hu
      rw [smul_eq_mul, ← mkFrac_smul]
      exact Submodule.smul_mem _ r hu

/-! ## Part 2: Coordinate-Map Pole Filtration on `localCohomMod A t` -/

end PermRegularBasicsProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.PermRegularBasicsBundle.{u} where
  pow_mul_mem_powIdeal := fun {_} _ {_ _} hreg S i hi n k x hx =>
    HodgeComputer.CechDeRham.IsPermRegular.pow_mul_mem_powIdeal hreg S i hi n k x hx
  localization_away := fun {_} _ {_ _} hreg x B _ _ _ =>
    HodgeComputer.CechDeRham.IsPermRegular.localization_away hreg x B
  comp_emb := fun {_} _ {_ _ _} hreg f =>
    HodgeComputer.CechDeRham.IsPermRegular.comp_emb hreg f
  mkMod_eq_zero_iff := fun {_} _ {_ _} hreg a α =>
    HodgeComputer.CechDeRham.mkMod_eq_zero_iff hreg a α
