-- Prove2me | solution 1 for BoundInfo.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:47:48.506083+00:00
-- url     : https://prove2.me/submissions/5339a460-7b93-44fa-91e1-c6e626166d07

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false
open Classical
open BoundInfo in
theorem c1_reindex {U A B : Type*} [Fintype U] [Fintype A] [Fintype B] (r : U × B → ℝ)
    (e : A ≃ B) : mutualInfo (fun q : U × A => r (q.1, e q.2)) = mutualInfo r := by
  unfold mutualInfo entropy
  have h1 : ∀ u, ∑ a, r (u, e a) = ∑ b, r (u, b) := fun u => e.sum_comp fun b => r (u, b)
  have h2 : ∑ a, Real.negMulLog (∑ u, r (u, e a)) / Real.log 2 =
      ∑ b, Real.negMulLog (∑ u, r (u, b)) / Real.log 2 :=
    e.sum_comp fun b => Real.negMulLog (∑ u, r (u, b)) / Real.log 2
  have h3 : ∑ q : U × A, Real.negMulLog (r (q.1, e q.2)) / Real.log 2 =
      ∑ q : U × B, Real.negMulLog (r q) / Real.log 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun u _ =>
      e.sum_comp fun b => Real.negMulLog (r (u, b)) / Real.log 2
  simp only [h1]
  rw [h2, h3]

open BoundInfo in
/-- Chain rule: the mutual information of `U` and `(A, S)`, sliced along `S`. -/
theorem c1_chain {U A S : Type*} [Fintype U] [Fintype A] [Fintype S] (r : U × A × S → ℝ) :
    mutualInfo r = entropy (fun u => ∑ s, ∑ a, r (u, a, s)) +
      ∑ s, (mutualInfo (fun q : U × A => r (q.1, q.2, s)) -
        entropy (fun u => ∑ a, r (u, a, s))) := by
  unfold mutualInfo entropy
  have h1 : ∀ u, ∑ b : A × S, r (u, b) = ∑ s, ∑ a, r (u, a, s) := fun u => by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [h1]
  have h2 : ∑ b : A × S, Real.negMulLog (∑ u, r (u, b)) / Real.log 2 =
      ∑ s, ∑ a, Real.negMulLog (∑ u, r (u, a, s)) / Real.log 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h3 : ∑ q : U × A × S, Real.negMulLog (r q) / Real.log 2 =
      ∑ s, ∑ q : U × A, Real.negMulLog (r (q.1, q.2, s)) / Real.log 2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun u _ => Finset.sum_comm, Finset.sum_comm]
  rw [h2, h3, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

open BoundInfo in
theorem c1_scale {A : Type*} [Fintype A] (c : ℝ) (p : A → ℝ) :
    entropy (fun a => c * p a) = c * entropy p + (∑ a, p a) * (Real.negMulLog c / Real.log 2) := by
  unfold entropy
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.negMulLog_mul]; ring

open BoundInfo in
theorem c1_scale_mi {U A : Type*} [Fintype U] [Fintype A] (c : ℝ) (p : U × A → ℝ) :
    mutualInfo (fun a => c * p a) =
      c * mutualInfo p + (∑ a, p a) * (Real.negMulLog c / Real.log 2) := by
  unfold mutualInfo
  simp only [← Finset.mul_sum]
  rw [c1_scale, c1_scale, c1_scale]
  have h1 : ∑ u, ∑ a, p (u, a) = ∑ q, p q := (Fintype.sum_prod_type p).symm
  have h2 : ∑ a, ∑ u, p (u, a) = ∑ q, p q := (Fintype.sum_prod_type_right p).symm
  rw [h1, h2]; ring

open BoundInfo in
theorem c1_push_sum {U T Z : Type*} [Fintype T] [Fintype Z] (p : U × T → ℝ) (W : T → Z → ℝ)
    (hW : IsChannel W) (u : U) : ∑ z, pushChannel p W (u, z) = ∑ t, p (u, t) := by
  unfold pushChannel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  change ∑ z, p (u, t) * W t z = _
  rw [← Finset.mul_sum, (hW t).2, mul_one]

open BoundInfo in
/-- The less-noisy inequality holds for every finite (unnormalized) nonnegative measure. -/
theorem c1_measure {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    {WZ : T → Z → ℝ} {WJ : T → J → ℝ} (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) {k : ℕ} (p : Fin k × T → ℝ) (hp : ∀ a, 0 ≤ p a) :
    mutualInfo (pushChannel p WJ) ≤ mutualInfo (pushChannel p WZ) := by
  set m := ∑ a, p a with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun a _ => hp a
  rcases hm0.eq_or_lt with h0 | h0
  · have hz : p = fun _ => 0 := by
      funext a
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 h0.symm a (Finset.mem_univ a)
    rw [hz]
    simp [pushChannel, mutualInfo, entropy]
  · have hlaw : IsLaw (fun a => m⁻¹ * p a) :=
      ⟨fun a => mul_nonneg (inv_nonneg.2 hm0) (hp a), by
        rw [← Finset.mul_sum, ← hm, inv_mul_cancel₀ h0.ne']⟩
    have key : ∀ {O : Type _} [Fintype O] (W : T → O → ℝ), IsChannel W →
        mutualInfo (pushChannel (fun a => m⁻¹ * p a) W) =
          m⁻¹ * mutualInfo (pushChannel p W) + m * (Real.negMulLog m⁻¹ / Real.log 2) := by
      intro O _ W hW
      have e : pushChannel (fun a => m⁻¹ * p a) W = fun a => m⁻¹ * pushChannel p W a := by
        funext a
        simp only [pushChannel, Finset.mul_sum, mul_assoc]
      rw [e, c1_scale_mi, Fintype.sum_prod_type]
      simp only [c1_push_sum p W hW]
      rw [hm, Fintype.sum_prod_type]
    have key2 : ∀ {O : Type _} [Fintype O] (W : T → O → ℝ), IsChannel W →
        mutualInfo (pushChannel (fun a => m⁻¹ * p a) W) =
          m⁻¹ * mutualInfo (pushChannel p W) + m * (Real.negMulLog m⁻¹ / Real.log 2) := by
      intro O _ W hW
      have e : pushChannel (fun a => m⁻¹ * p a) W = fun a => m⁻¹ * pushChannel p W a := by
        funext a
        simp only [pushChannel, Finset.mul_sum, mul_assoc]
      rw [e, c1_scale_mi, Fintype.sum_prod_type]
      simp only [c1_push_sum p W hW]
      rw [hm, Fintype.sum_prod_type]
    have h1 := h k _ hlaw
    rw [key WJ hJ, key2 WZ hZ] at h1
    exact le_of_mul_le_mul_left (by linarith) (inv_pos.2 h0)

open BoundInfo in
/-- Slice-wise comparison: if for every `s` the two slices come from the same measure through the
two channels, the joint mutual informations compare. -/
theorem c1_slices {T Z J S : Type*} [Fintype T] [Fintype Z] [Fintype J] [Fintype S]
    {WZ : T → Z → ℝ} {WJ : T → J → ℝ} (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) {k : ℕ} (p : S → Fin k × T → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    mutualInfo (fun q : Fin k × J × S => pushChannel (p q.2.2) WJ (q.1, q.2.1)) ≤
      mutualInfo (fun q : Fin k × Z × S => pushChannel (p q.2.2) WZ (q.1, q.2.1)) := by
  rw [c1_chain, c1_chain]
  simp only [c1_push_sum _ _ hZ, c1_push_sum _ _ hJ]
  refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => sub_le_sub_right ?_ _)
  exact c1_measure hZ hJ h (p s) (hp s)

open BoundInfo in
theorem c1_prod_channel {T Z : Type*} [Fintype Z] {W : T → Z → ℝ} (hW : IsChannel W) (n : ℕ) :
    IsChannel (prodChannel n W) := by
  intro t
  refine ⟨fun z => Finset.prod_nonneg fun i _ => (hW (t i)).1 (z i), ?_⟩
  unfold prodChannel
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  exact Finset.prod_eq_one fun i _ => (hW (t i)).2

open BoundInfo in
theorem c1_push_cons {U T Z : Type*} [Fintype T] (W : T → Z → ℝ) (n : ℕ)
    (p : U × (Fin (n + 1) → T) → ℝ) (u : U) (z : Z) (zs : Fin n → Z) :
    pushChannel p (prodChannel (n + 1) W) (u, Fin.consEquiv (fun _ => Z) (z, zs)) =
      ∑ t : T, ∑ ts : Fin n → T, p (u, Fin.consEquiv (fun _ => T) (t, ts)) *
        (W t z * prodChannel n W ts zs) := by
  unfold pushChannel
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => T)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun ts _ => ?_
  congr 1
  unfold prodChannel
  rw [Fin.prod_univ_succ]
  simp [Fin.consEquiv]

open BoundInfo in
theorem c1_main {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    (WZ : T → Z → ℝ) (WJ : T → J → ℝ) (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) (n : ℕ) :
    LessNoisy (prodChannel n WZ) (prodChannel n WJ) := by
  induction n with
  | zero =>
    intro k p _
    have e : (fun q : Fin k × (Fin 0 → J) => pushChannel p (prodChannel 0 WZ)
        (q.1, (Equiv.ofUnique (Fin 0 → J) (Fin 0 → Z)) q.2)) = pushChannel p (prodChannel 0 WJ) := by
      funext q
      simp [pushChannel, prodChannel]
    rw [← e, c1_reindex]
  | succ n ih =>
    intro k p hp
    rw [← c1_reindex (pushChannel p (prodChannel (n + 1) WJ)) (Fin.consEquiv (fun _ => J)),
      ← c1_reindex (pushChannel p (prodChannel (n + 1) WZ)) (Fin.consEquiv (fun _ => Z))]
    -- the mixed law: first output through `WZ`, the others through `WJ`
    let mid : Fin k × Z × (Fin n → J) → ℝ := fun q =>
      ∑ t : T, ∑ ts : Fin n → T, p (q.1, Fin.consEquiv (fun _ => T) (t, ts)) *
        (WZ t q.2.1 * prodChannel n WJ ts q.2.2)
    trans mutualInfo mid
    · have := c1_slices hZ hJ h (S := Fin n → J) (fun s a =>
        ∑ ts : Fin n → T, p (a.1, Fin.consEquiv (fun _ => T) (a.2, ts)) * prodChannel n WJ ts s)
        (fun s a => Finset.sum_nonneg fun ts _ => mul_nonneg (hp.1 _)
          ((c1_prod_channel hJ n ts).1 s))
      refine le_of_eq_of_le ?_ (this.trans_eq ?_)
      · congr 1
        funext ⟨u, j, s⟩
        change pushChannel p (prodChannel (n + 1) WJ) (u, Fin.consEquiv (fun _ => J) (j, s)) = _
        rw [c1_push_cons]
        unfold pushChannel
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ts _ => by ring
      · congr 1
        funext ⟨u, z, s⟩
        change pushChannel _ WZ (u, z) = _
        unfold pushChannel
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ts _ => by ring
    · have := c1_slices (c1_prod_channel hZ n) (c1_prod_channel hJ n) ih (S := Z) (fun z a =>
        ∑ t : T, p (a.1, Fin.consEquiv (fun _ => T) (t, a.2)) * WZ t z)
        (fun s a => Finset.sum_nonneg fun t _ => mul_nonneg (hp.1 _) ((hZ t).1 s))
      rw [← c1_reindex _ (Equiv.prodComm Z (Fin n → J)),
        ← c1_reindex _ (Equiv.prodComm Z (Fin n → Z))] at this
      refine le_of_eq_of_le ?_ (this.trans_eq ?_)
      · congr 1
        funext ⟨u, z, s⟩
        change _ = pushChannel _ (prodChannel n WJ) (u, s)
        unfold pushChannel
        change ∑ t : T, ∑ ts : Fin n → T, _ = _
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ts _ => ?_
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
        ring
      · congr 1
        funext ⟨u, z, s⟩
        change pushChannel _ (prodChannel n WZ) (u, s) =
          pushChannel p (prodChannel (n + 1) WZ) (u, Fin.consEquiv (fun _ => Z) (z, s))
        rw [c1_push_cons]
        unfold pushChannel
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ts _ => ?_
        simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
        ring

open BoundInfo in
theorem solution {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    (WZ : T → Z → ℝ) (WJ : T → J → ℝ) (hZ : IsChannel WZ) (hJ : IsChannel WJ)
    (h : LessNoisy WZ WJ) (n : ℕ) :
    LessNoisy (prodChannel n WZ) (prodChannel n WJ) :=
  c1_main WZ WJ hZ hJ h n
