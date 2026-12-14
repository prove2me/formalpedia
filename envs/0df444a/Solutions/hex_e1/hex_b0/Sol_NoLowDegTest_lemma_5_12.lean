-- Prove2me | solution 1 for NoLowDegTest.lemma_5_12
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:27:35.835453+00:00
-- url     : https://prove2.me/submissions/1ff552ac-c5bf-47de-8ab3-7263ffc8fb97

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_e1b03feb

variable {m q : ℕ} [Fact q.Prime]

def red (q n : ℕ) : ℕ := if n < q then n else n - (q - 1)

lemma red_lt {a b : ℕ} (ha : a < q) (hb : b < q) : red q (a + b) < q := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  unfold red; split_ifs with h <;> omega

omit [Fact q.Prime] in
lemma red_le (n : ℕ) : red q n ≤ n := by unfold red; split_ifs <;> omega

lemma pow_red (x : ZMod q) {a b : ℕ} (ha : a < q) (hb : b < q) :
    x ^ a * x ^ b = x ^ red q (a + b) := by
  rw [← pow_add]
  unfold red
  split_ifs with h
  · rfl
  · have h1 : a + b = (a + b - q) + q := by omega
    rw [h1, pow_add, ZMod.pow_card, ← pow_succ]
    congr 1
    omega

lemma monomial_mul (α β : Fin m → Fin q) :
    (monomial α : (Fin m → ZMod q) → ZMod q) * monomial β =
      monomial (fun i => (⟨red q (α i + β i), red_lt (α i).2 (β i).2⟩ : Fin q)) := by
  funext x
  simp only [Pi.mul_apply, monomial]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact pow_red (x i) (α i).2 (β i).2

lemma mul_mem {d e : ℤ} {g h : (Fin m → ZMod q) → ZMod q} (hg : g ∈ polySpace m q d)
    (hh : h ∈ polySpace m q e) : g * h ∈ polySpace m q (d + e) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, rfl⟩ := hy
      rw [monomial_mul]
      apply Submodule.subset_span
      refine ⟨⟨_, ?_⟩, rfl⟩
      have h1 : (∑ i, ((⟨red q ((α.1 i : ℕ) + (β.1 i : ℕ)), red_lt (α.1 i).2 (β.1 i).2⟩ : Fin q) : ℕ))
          ≤ (∑ i, (α.1 i : ℕ)) + ∑ i, (β.1 i : ℕ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => red_le _
      have h2 := α.2
      have h3 := β.2
      push_cast at h1 h2 h3 ⊢
      linarith
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma one_mem : (1 : (Fin m → ZMod q) → ZMod q) ∈ polySpace m q 1 := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have h : (1 : (Fin m → ZMod q) → ZMod q) = monomial (fun _ => (⟨0, by omega⟩ : Fin q)) := by
    funext x; simp [monomial]
  rw [h]
  exact Submodule.subset_span ⟨⟨_, by simp⟩, rfl⟩

lemma coord_mem (k : Fin m) : (fun x : Fin m → ZMod q => x k) ∈ polySpace m q 1 := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have h : (fun x : Fin m → ZMod q => x k) =
      monomial (fun i => (⟨if i = k then 1 else 0, by split_ifs <;> omega⟩ : Fin q)) := by
    funext x
    simp only [monomial]
    rw [Finset.prod_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h]
  refine Submodule.subset_span ⟨⟨_, ?_⟩, rfl⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma exists_dual {d : ℤ} {t : ℕ} (u : Fin t → (Fin m → ZMod q))
    (hU : LinearIndependent (ZMod q) (fun i => column m q d (u i))) :
    ∃ g : Fin t → ((Fin m → ZMod q) → ZMod q), (∀ j, g j ∈ polySpace m q d) ∧
      ∀ i j, g j (u i) = if j = i then 1 else 0 := by
  classical
  let f : (Fin t → ZMod q) →ₗ[ZMod q] (Monos m q d → ZMod q) :=
    Fintype.linearCombination (ZMod q) (fun i => column m q d (u i))
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro β hβ
    have h1 := Fintype.linearIndependent_iff.mp hU β (by
      simpa [f, Fintype.linearCombination_apply] using hβ)
    funext i; exact h1 i
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective f hf
  refine ⟨fun j => ∑ α : Monos m q d, ψ (Pi.single α 1) j • monomial α.1, ?_, ?_⟩
  · intro j
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  · intro i j
    have h1 : ψ (column m q d (u i)) = Pi.single i 1 := by
      have h2 : f (Pi.single i 1) = column m q d (u i) := by
        simp [f, Fintype.linearCombination_apply, Pi.single_apply]
      rw [← h2]
      exact congrArg (fun F => F (Pi.single i 1)) hψ
    have hlin : ∀ v : Monos m q d → ZMod q, ψ v j = ∑ α, v α * ψ (Pi.single α 1) j := by
      intro v
      conv_lhs => rw [← Finset.univ_sum_single v]
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro α _
      have h3 : (Pi.single α (v α) : Monos m q d → ZMod q) = v α • Pi.single α 1 := by
        ext β; simp [Pi.single_apply]
      rw [h3, map_smul]
      simp [smul_eq_mul]
    have h4 := hlin (column m q d (u i))
    rw [h1] at h4
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Pi.single_apply] at h4
    rw [h4]
    apply Finset.sum_congr rfl
    intro α _
    simp only [column, EMat]
    ring

lemma sum_single_mul {t : ℕ} (u : Fin t ↪ (Fin m → ZMod q)) (c : Fin t → ZMod q)
    (f : (Fin m → ZMod q) → ZMod q) :
    ∑ x, (∑ i, Pi.single (u i) (c i) : (Fin m → ZMod q) → ZMod q) x * f x =
      ∑ i, c i * f (u i) := by
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [Pi.single_apply]

end P2M_e1b03feb

open P2M_e1b03feb in
theorem solution {m q : ℕ} [Fact q.Prime] (d t : ℕ) (u : Fin t ↪ (Fin m → ZMod q))
    (c : Fin t → (ZMod q)ˣ) (hU : LinearIndependent (ZMod q) (fun i => column m q d (u i))) :
    ∀ e' : (Fin m → ZMod q) → ZMod q, wt e' ≤ t →
      simD m q ((2 * d + 1 : ℕ) : ℤ) e' (∑ i, Pi.single (u i) (c i : ZMod q)) →
      e' = ∑ i, Pi.single (u i) (c i : ZMod q) := by
  intro e' hwt hsim
  obtain ⟨g, hgP, hgu⟩ := exists_dual (d := (d : ℤ)) u hU
  have hdeg : ((2 * d + 1 : ℕ) : ℤ) = ((d : ℤ) + (d : ℤ)) + 1 := by push_cast; ring
  have key : ∀ j, ∀ h ∈ polySpace m q (d : ℤ), ∀ ℓ ∈ polySpace m q 1,
      ∑ x, e' x * (g j x * h x * ℓ x) = (c j : ZMod q) * (h (u j) * ℓ (u j)) := by
    intro j h hh ℓ hℓ
    have hf : g j * h * ℓ ∈ polySpace m q ((2 * d + 1 : ℕ) : ℤ) := by
      rw [hdeg]; exact mul_mem (mul_mem (hgP j) hh) hℓ
    have h1 := hsim _ hf
    simp only [Pi.mul_apply] at h1
    rw [h1, sum_single_mul]
    rw [Finset.sum_eq_single j]
    · simp [hgu]
    · intro i _ hij; simp [hgu, Ne.symm hij]
    · simp
  set W : Finset (Fin m → ZMod q) := Finset.univ.filter (fun x => e' x ≠ 0) with hW
  have hWcard : W.card ≤ t := hwt
  have hmemW : ∀ x, x ∈ W ↔ e' x ≠ 0 := by intro x; simp [W]
  let R : (Fin t → ZMod q) →ₗ[ZMod q] (W → ZMod q) :=
    { toFun := fun β w => ∑ k, β k * g k w
      map_add' := by intro a b; funext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r a; funext w; simp [Finset.mul_sum, mul_assoc] }
  have hRapp : ∀ β w, R β w = ∑ k, β k * g k w := fun _ _ => rfl
  have hsumP : ∀ β : Fin t → ZMod q, (∑ k, β k • g k) ∈ polySpace m q (d : ℤ) := fun β =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hgP k)
  have hsumapp : ∀ (β : Fin t → ZMod q) x, (∑ k, β k • g k) x = ∑ k, β k * g k x := by
    intro β x; simp [Finset.sum_apply]
  have hRinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    funext j
    have hβw : ∀ w ∈ W, ∑ k, β k * g k w = 0 := fun w hw => by
      have := congrFun hβ ⟨w, hw⟩
      rw [hRapp] at this
      simpa using this
    have h1 := key j _ (hsumP β) 1 one_mem
    have hL : ∑ x, e' x * (g j x * (∑ k, β k • g k) x * (1 : (Fin m → ZMod q) → ZMod q) x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : e' x = 0
      · simp [hx]
      · rw [hsumapp, hβw x ((hmemW x).2 hx)]; simp
    rw [hL, hsumapp] at h1
    have hev : ∑ k, β k * g k (u j) = β j := by
      simp only [hgu]
      simp
    rw [hev] at h1
    simp only [Pi.one_apply, mul_one] at h1
    exact (Units.mul_right_eq_zero (c j)).mp h1.symm
  have hdim : Module.finrank (ZMod q) (Fin t → ZMod q) = Module.finrank (ZMod q) (W → ZMod q) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hRinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at h1 ⊢
    omega
  have hWcard' : W.card = t := by
    have := hdim
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at this
    omega
  have hRsurj : Function.Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hRinj
  have hloc : ∀ x ∈ W, ∃ h ∈ polySpace m q (d : ℤ), ∀ w ∈ W, h w = if w = x then 1 else 0 := by
    intro x hx
    obtain ⟨β, hβ⟩ := hRsurj (Pi.single ⟨x, hx⟩ 1)
    refine ⟨∑ k, β k • g k, hsumP β, ?_⟩
    intro w hw
    have := congrFun hβ ⟨w, hw⟩
    rw [hRapp] at this
    rw [hsumapp, this]
    simp [Pi.single_apply, Subtype.ext_iff]
  have hkeyloc : ∀ x ∈ W, ∀ h ∈ polySpace m q (d : ℤ), (∀ w ∈ W, h w = if w = x then 1 else 0) →
      ∀ j, ∀ ℓ ∈ polySpace m q 1, e' x * (g j x * ℓ x) = (c j : ZMod q) * (h (u j) * ℓ (u j)) := by
    intro x hx h hh hhW j ℓ hℓ
    rw [← key j h hh ℓ hℓ]
    rw [Finset.sum_eq_single x]
    · rw [hhW x hx]; simp
    · intro y _ hyx
      by_cases hy : e' y = 0
      · simp [hy]
      · rw [hhW y ((hmemW y).2 hy), if_neg hyx]; simp
    · simp
  have hpt : ∀ x ∈ W, ∀ j, g j x ≠ 0 → x = u j := by
    intro x hx j hgx
    obtain ⟨h, hh, hhW⟩ := hloc x hx
    have h1 := hkeyloc x hx h hh hhW j 1 one_mem
    simp only [Pi.one_apply, mul_one] at h1
    funext k
    have h2 := hkeyloc x hx h hh hhW j (fun y => y k) (coord_mem k)
    have hne : e' x * g j x ≠ 0 := mul_ne_zero ((hmemW x).1 hx) hgx
    have h3 : e' x * g j x * x k = e' x * g j x * u j k := by
      calc e' x * g j x * x k = e' x * (g j x * x k) := by ring
        _ = (c j : ZMod q) * (h (u j) * u j k) := h2
        _ = ((c j : ZMod q) * h (u j)) * u j k := by ring
        _ = e' x * g j x * u j k := by rw [h1]
    exact mul_left_cancel₀ hne h3
  have hWsub : ∀ x ∈ W, ∃ j, x = u j := by
    intro x hx
    obtain ⟨β, hβ⟩ := hRsurj (Pi.single ⟨x, hx⟩ 1)
    have h1 := congrFun hβ ⟨x, hx⟩
    rw [hRapp, Pi.single_eq_same] at h1
    by_contra hcon
    push Not at hcon
    have h2 : ∀ k, g k x = 0 := by
      intro k; by_contra hk; exact hcon k (hpt x hx k hk)
    rw [Finset.sum_eq_zero (fun k _ => by rw [h2 k, mul_zero])] at h1
    exact zero_ne_one h1
  have hWeq : W = Finset.univ.map u := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, rfl⟩ := hWsub x hx
      simp
    · simp [hWcard']
  have huW : ∀ j, u j ∈ W := by intro j; rw [hWeq]; simp
  have hval : ∀ j, e' (u j) = c j := by
    intro j
    obtain ⟨h, hh, hhW⟩ := hloc (u j) (huW j)
    have h1 := hkeyloc (u j) (huW j) h hh hhW j 1 one_mem
    rw [hhW (u j) (huW j), if_pos rfl] at h1
    simpa [hgu] using h1
  funext x
  by_cases hx : ∃ j, x = u j
  · obtain ⟨j, rfl⟩ := hx
    rw [hval j, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.single_apply, if_neg]
      intro h; exact hij (u.injective h).symm
    · simp
  · push Not at hx
    have hx0 : e' x = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := hWsub x ((hmemW x).2 hne)
      exact hx j hj
    rw [hx0, Finset.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [Pi.single_apply, if_neg (hx i)]
