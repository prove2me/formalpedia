-- Prove2me | solution 1 for BoundInfo.proposition_C_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T13:47:50.251234+00:00
-- url     : https://prove2.me/submissions/c75a38e8-ee6f-4a17-8164-36b4edd6c576

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
import Definitions.hex_bb.hex_53.Def_BoundInfo_PauwelsSecretKeyRate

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


theorem c2_mi_nonneg {U B : Type*} [Fintype U] [Fintype B] (p : U × B → ℝ)
    (hp : ∀ q, 0 ≤ p q) (hm : ∑ q, p q ≤ 1) : 0 ≤ BoundInfo.mutualInfo p := by
  set a : U → ℝ := fun u => ∑ b, p (u, b) with ha
  set c : B → ℝ := fun b => ∑ u, p (u, b) with hc
  have sa : ∑ u, a u = ∑ q, p q := (Fintype.sum_prod_type p).symm
  have sc : ∑ b, c b = ∑ q, p q := (Fintype.sum_prod_type_right p).symm
  have e1 : ∑ u, Real.negMulLog (a u) = -∑ q : U × B, p q * Real.log (a q.1) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [← Finset.sum_mul]
    rw [Real.negMulLog, neg_mul]
  have e2 : ∑ b, Real.negMulLog (c b) = -∑ q : U × B, p q * Real.log (c q.2) := by
    rw [Fintype.sum_prod_type_right, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [← Finset.sum_mul]
    rw [Real.negMulLog, neg_mul]
  have key : ∀ q : U × B, p q - a q.1 * c q.2 ≤
      p q * Real.log (p q) - p q * Real.log (a q.1) - p q * Real.log (c q.2) := by
    rintro ⟨u, b⟩
    have hau : p (u, b) ≤ a u := Finset.single_le_sum (fun b _ => hp (u, b)) (Finset.mem_univ b)
    have hcb : p (u, b) ≤ c b :=
      Finset.single_le_sum (f := fun u => p (u, b)) (fun u _ => hp (u, b)) (Finset.mem_univ u)
    rcases (hp (u, b)).eq_or_lt with h0 | h0
    · rw [← h0] at hau hcb ⊢
      simp only [zero_mul, sub_zero, zero_sub, neg_nonpos]
      exact mul_nonneg hau hcb
    · have ha0 := h0.trans_le hau
      have hc0 := h0.trans_le hcb
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha0 hc0) h0)
      rw [Real.log_div (mul_pos ha0 hc0).ne' h0.ne', Real.log_mul ha0.ne' hc0.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 h0.le
      have h3 : p (u, b) * (a u * c b / p (u, b) - 1) = a u * c b - p (u, b) := by
        field_simp
      rw [h3] at h2
      change p (u, b) - a u * c b ≤ p (u, b) * Real.log (p (u, b)) -
        p (u, b) * Real.log (a u) - p (u, b) * Real.log (c b)
      linarith
  have hs := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => key q
  simp only [Finset.sum_sub_distrib] at hs
  have h4 : ∑ q : U × B, a q.1 * c q.2 = (∑ q, p q) * ∑ q, p q := by
    rw [Fintype.sum_prod_type]
    change ∑ u, ∑ b, a u * c b = _
    rw [← Finset.sum_mul_sum, sa, sc]
  have hm0 : 0 ≤ ∑ q, p q := Finset.sum_nonneg fun q _ => hp q
  have h5 : BoundInfo.mutualInfo p = (∑ q, p q * Real.log (p q) -
      ∑ q : U × B, p q * Real.log (a q.1) - ∑ q : U × B, p q * Real.log (c q.2)) /
        Real.log 2 := by
    have e3 : ∑ q, Real.negMulLog (p q) = -∑ q, p q * Real.log (p q) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => by rw [Real.negMulLog, neg_mul]
    unfold BoundInfo.mutualInfo BoundInfo.entropy
    simp only [← Finset.sum_div]
    change (∑ u, Real.negMulLog (a u)) / _ + (∑ b, Real.negMulLog (c b)) / _ - _ = _
    rw [e1, e2, e3]; ring
  rw [h5]
  refine div_nonneg ?_ (Real.log_nonneg one_le_two)
  nlinarith


open BoundInfo in
/-- A deterministic interaction has at most one transcript. -/
theorem c2_unique {X Y : Type*} {n : ℕ} (π : KeyProtocol X Y n) (xs : Fin n → X) (ys : Fin n → Y)
    (ra : Fin π.a) (rb : Fin π.b) (t t' : Fin π.rounds → Fin π.M)
    (h : π.Produces xs ys ra rb t) (h' : π.Produces xs ys ra rb t') : t = t' := by
  have key : ∀ m : ℕ, ∀ i : Fin π.rounds, (i : ℕ) = m → t i = t' i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hpre : transcriptPrefix t i = transcriptPrefix t' i := by
        unfold transcriptPrefix
        refine List.ext_getElem (by simp) fun j h1 h2 => ?_
        have hj : j < i := by
          have := h1
          rw [List.length_take] at this
          exact (lt_min_iff.1 this).1
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
        exact ih j (hi ▸ hj) _ rfl
      rw [h i, h' i, hpre]
  exact funext fun i => key i i rfl

open BoundInfo in
/-- The part of the protocol law that does not involve Eve's channel. -/
noncomputable def c2G {X Y : Type*} {n : ℕ} (pXY : X × Y → ℝ) (π : KeyProtocol X Y n)
    (ka kb : Fin π.K) (f : Fin π.rounds → Fin π.M) (t : Fin n → X × Y) : ℝ :=
  (∏ i, pXY (t i)) * ∑ ra : Fin π.a, ∑ rb : Fin π.b, π.pA ra * π.pB rb *
    (if π.Produces (fun i => (t i).1) (fun i => (t i).2) ra rb f ∧
      π.keyA (fun i => (t i).1) ra f = ka ∧ π.keyB (fun i => (t i).2) rb f = kb then 1 else 0)

theorem c2_alg (a b c d x y : ℝ) (h : x = y) : a * b * c * d * x = a * (c * d * y) * b := by
  subst h; ring

open BoundInfo in
theorem c2_law {X Y Z : Type*} [Fintype X] [Fintype Y] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (π : KeyProtocol X Y n) (ka kb : Fin π.K) (zs : Fin n → Z)
    (f : Fin π.rounds → Fin π.M) :
    π.law (withEve pXY W) ((ka, kb), (zs, f)) =
      ∑ t : Fin n → X × Y, c2G pXY π ka kb f t * prodChannel n W t zs := by
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  unfold KeyProtocol.law
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun ys _ => ?_
  unfold c2G prodChannel withEve
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  rw [Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ra _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun rb _ => ?_
  exact c2_alg _ _ _ _ _ _ rfl

open BoundInfo in
theorem c2_marg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (hW : IsChannel W) (π : KeyProtocol X Y n) (ka kb : Fin π.K)
    (f : Fin π.rounds → Fin π.M) :
    ∑ zs : Fin n → Z, π.law (withEve pXY W) ((ka, kb), (zs, f)) =
      ∑ t : Fin n → X × Y, c2G pXY π ka kb f t := by
  simp only [c2_law]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, (c1_prod_channel hW n t).2, mul_one]

open BoundInfo in
theorem c2_error {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (hW : IsChannel W) (π : KeyProtocol X Y n) :
    π.errorProb (withEve pXY W) = ∑ k : Fin π.K × Fin π.K, ∑ f : Fin π.rounds → Fin π.M,
      if k.1 ≠ k.2 then ∑ t : Fin n → X × Y, c2G pXY π k.1 k.2 f t else 0 := by
  unfold KeyProtocol.errorProb
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : k.1 ≠ k.2
  · simp only [if_pos h]
    exact c2_marg pXY W hW π k.1 k.2 f
  · simp only [if_neg h, Finset.sum_const_zero]

open BoundInfo in
theorem c2_key {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (hW : IsChannel W) (π : KeyProtocol X Y n) :
    π.keyLawA (withEve pXY W) = fun ka => ∑ kb : Fin π.K, ∑ f : Fin π.rounds → Fin π.M,
      ∑ t : Fin n → X × Y, c2G pXY π ka kb f t := by
  funext ka
  unfold KeyProtocol.keyLawA
  refine Finset.sum_congr rfl fun kb _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => c2_marg pXY W hW π ka kb f

open BoundInfo in
theorem c2_leak {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ} (pXY : X × Y → ℝ)
    (W : X × Y → Z → ℝ) (π : KeyProtocol X Y n) :
    π.leakage (withEve pXY W) =
      mutualInfo (fun q : Fin π.K × (Fin n → Z) × (Fin π.rounds → Fin π.M) =>
        pushChannel (fun a : Fin π.K × (Fin n → X × Y) => ∑ kb, c2G pXY π a.1 kb q.2.2 a.2)
          (prodChannel n W) (q.1, q.2.1)) := by
  unfold KeyProtocol.leakage
  congr 1
  funext ⟨ka, zs, f⟩
  simp only [c2_law, pushChannel, Finset.sum_mul]
  rw [Finset.sum_comm]

open BoundInfo in
theorem c2G_nonneg {X Y : Type*} {n : ℕ} (pXY : X × Y → ℝ) (hp : ∀ a, 0 ≤ pXY a)
    (π : KeyProtocol X Y n) (hπ : π.IsValid) (ka kb : Fin π.K) (f : Fin π.rounds → Fin π.M)
    (t : Fin n → X × Y) : 0 ≤ c2G pXY π ka kb f t := by
  unfold c2G
  refine mul_nonneg (Finset.prod_nonneg fun i _ => hp _) (Finset.sum_nonneg fun ra _ =>
    Finset.sum_nonneg fun rb _ => mul_nonneg (mul_nonneg (hπ.1.1 ra) (hπ.2.1.1 rb)) ?_)
  split_ifs <;> norm_num

open BoundInfo in
theorem c2G_mass {X Y : Type*} [Fintype X] [Fintype Y] {n : ℕ} (pXY : X × Y → ℝ)
    (hp : IsLaw pXY) (π : KeyProtocol X Y n) (hπ : π.IsValid) :
    ∑ t : Fin n → X × Y, ∑ w : Fin π.K × Fin π.K × (Fin π.rounds → Fin π.M),
      c2G pXY π w.1 w.2.1 w.2.2 t ≤ 1 := by
  have h1 : ∑ t : Fin n → X × Y, ∏ i, pXY (t i) = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun i _ => hp.2
  rw [← h1]
  refine Finset.sum_le_sum fun t _ => ?_
  unfold c2G
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hp.1 _) ?_
  rw [Finset.sum_comm]
  have h2 : ∑ ra, ∑ rb, π.pA ra * π.pB rb = 1 := by
    rw [← Finset.sum_mul_sum, hπ.1.2, hπ.2.1.2, one_mul]
  refine le_of_le_of_eq ?_ h2
  refine Finset.sum_le_sum fun ra _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun rb _ => ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (mul_nonneg (hπ.1.1 ra) (hπ.2.1.1 rb)) ?_
  rw [Finset.sum_boole]
  have : (Finset.univ.filter fun w : Fin π.K × Fin π.K × (Fin π.rounds → Fin π.M) =>
      π.Produces (fun i => (t i).1) (fun i => (t i).2) ra rb w.2.2 ∧
      π.keyA (fun i => (t i).1) ra w.2.2 = w.1 ∧
      π.keyB (fun i => (t i).2) rb w.2.2 = w.2.1).card ≤ 1 := by
    refine Finset.card_le_one.2 fun v hv w hw => ?_
    obtain ⟨a1, a2, a3⟩ := (Finset.mem_filter.1 hv).2
    obtain ⟨b1, b2, b3⟩ := (Finset.mem_filter.1 hw).2
    have hf := c2_unique π _ _ ra rb _ _ a1 b1
    refine Prod.ext ?_ (Prod.ext ?_ hf)
    · rw [← a2, ← b2, hf]
    · rw [← a3, ← b3, hf]
  exact_mod_cast this

open BoundInfo in
theorem c2_leak_nonneg {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n : ℕ}
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (W : X × Y → Z → ℝ) (hW : IsChannel W)
    (π : KeyProtocol X Y n) (hπ : π.IsValid) : 0 ≤ π.leakage (withEve pXY W) := by
  rw [c2_leak]
  refine c2_mi_nonneg _ (fun q => Finset.sum_nonneg fun t _ => mul_nonneg
    (Finset.sum_nonneg fun kb _ => c2G_nonneg pXY hp.1 π hπ _ _ _ _)
    ((c1_prod_channel hW n t).1 _)) ?_
  refine le_of_eq_of_le ?_ (c2G_mass pXY hp π hπ)
  rw [Fintype.sum_prod_type]
  have h1 : ∀ ka : Fin π.K, ∑ q : (Fin n → Z) × (Fin π.rounds → Fin π.M),
      pushChannel (fun a : Fin π.K × (Fin n → X × Y) => ∑ kb, c2G pXY π a.1 kb q.2 a.2)
        (prodChannel n W) (ka, q.1) =
      ∑ f : Fin π.rounds → Fin π.M, ∑ t : Fin n → X × Y, ∑ kb, c2G pXY π ka kb f t := by
    intro ka
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    exact c1_push_sum (fun a : Fin π.K × (Fin n → X × Y) => ∑ kb, c2G pXY π a.1 kb f a.2)
      (prodChannel n W) (c1_prod_channel hW n) ka
  refine (Finset.sum_congr rfl fun ka _ => h1 ka).trans ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → X × Y))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ka _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := (Finset.univ : Finset (Fin π.K)))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]

open BoundInfo in
theorem c2_main {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (WZ : X × Y → Z → ℝ) (WJ : X × Y → J → ℝ)
    (hZ : IsChannel WZ) (hJ : IsChannel WJ) (h : LessNoisy WZ WJ) :
    secretKeyRate (withEve pXY WZ) ≤ secretKeyRate (withEve pXY WJ) := by
  unfold secretKeyRate
  refine iSup_mono fun π => iSup_mono' fun hs => ⟨?_, le_rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨h1, ?_, ?_, ?_⟩
  · simp only [c2_error pXY WZ hZ] at h2
    simpa only [c2_error pXY WJ hJ] using h2
  · simp only [c2_key pXY WZ hZ] at h3
    simpa only [c2_key pXY WJ hJ] using h3
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun n => c2_leak_nonneg pXY hp WJ hJ (π n) (h1 n)) fun n => ?_
    change (π n).leakage _ ≤ (π n).leakage _
    rw [c2_leak, c2_leak]
    exact c1_slices (c1_prod_channel hZ n) (c1_prod_channel hJ n) (c1_main WZ WJ hZ hJ h n)
      (fun f a => ∑ kb, c2G pXY (π n) a.1 kb f a.2)
      (fun f a => Finset.sum_nonneg fun kb _ => c2G_nonneg pXY hp.1 (π n) (h1 n) _ _ _ _)

open BoundInfo in
theorem solution {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    (pXY : X × Y → ℝ) (hp : IsLaw pXY) (WZ : X × Y → Z → ℝ) (WJ : X × Y → J → ℝ)
    (hZ : IsChannel WZ) (hJ : IsChannel WJ) (h : LessNoisy WZ WJ) :
    secretKeyRate (withEve pXY WZ) ≤ secretKeyRate (withEve pXY WJ) :=
  c2_main pXY hp WZ WJ hZ hJ h
