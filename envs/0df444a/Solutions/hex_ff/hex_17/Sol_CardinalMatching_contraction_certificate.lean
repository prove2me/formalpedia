-- Prove2me | solution 1 for CardinalMatching.contraction_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:23:15.053624+00:00
-- url     : https://prove2.me/submissions/2bcff352-d5db-4845-89bc-f595392272d4

import Theorems.hex_03.hex_15.Thm_CardinalMatching_lemma_13
import Theorems.hex_2c.hex_04.Thm_CardinalMatching_lemma_14
import Theorems.hex_29.hex_77.Thm_CardinalMatching_lemma_15
import Theorems.hex_93.hex_c5.Thm_CardinalMatching_lemma_18
import Theorems.hex_17.hex_44.Thm_CardinalMatching_lemma_23
import Definitions.hex_56.hex_fe.Def_CardinalMatching_ModParams_xhat
import Theorems.hex_98.hex_64.Thm_CardinalMatching_lemma_12
import Theorems.hex_a6.hex_dc.Thm_CardinalMatching_lemma_16
import Mathlib
import Definitions.hex_98.hex_63.Def_CardinalMatching_IsFracPerfectMatching
import Definitions.hex_1c.hex_19.Def_CardinalMatching_IsParetoOptimal
import Definitions.hex_9d.hex_14.Def_CardinalMatching_weightedWelfare

open Finset CardinalMatching

namespace CMWeights

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
private theorem sandwich {L U : Finset K} (h : ∀ l ∈ L, ∀ r ∈ U, l ≤ r) :
    ∃ c : K, (∀ l ∈ L, l ≤ c) ∧ ∀ r ∈ U, c ≤ r := by
  by_cases hl : L.Nonempty
  · exact ⟨_, fun _ hl' => L.le_max' _ hl', h _ (L.max'_mem hl)⟩
  by_cases hu : U.Nonempty
  · exact ⟨U.min' hu, fun l hl' => (hl ⟨l,hl'⟩).elim, fun _ hr => U.min'_le _ hr⟩
  exact ⟨0, fun l hl' => (hl ⟨l,hl'⟩).elim, fun r hr => (hu ⟨r,hr⟩).elim⟩

/-- Finite Fourier-Motzkin elimination. If no member of a cone with all its prescribed
coordinates zero has positive value, then on any finite subset of the cone the value
is bounded above by a linear combination of those coordinates. -/
private theorem eliminate {M J : Type} [AddCommGroup M] [Module K M]
    (a : J → M →ₗ[K] K) (b : M →ₗ[K] K) (C : M → Prop)
    (hC : ∀ x y : M, C x → C y → ∀ s t : K, 0 ≤ s → 0 ≤ t → C (s • x + t • y))
    (S : Finset J) (h : ∀ x, C x → (∀ j ∈ S, a j x = 0) → b x ≤ 0)
    (V : Finset M) (hv : ∀ v ∈ V, C v) :
    ∃ p : J → K, ∀ v ∈ V, b v ≤ ∑ j ∈ S, p j * a j v := by
  classical
  induction S using Finset.induction_on generalizing C V with
  | empty =>
    exact ⟨0, fun v h' => by simpa using h v (hv v h') (by simp)⟩
  | @insert i S hi ih =>
    let L := V.filter (fun x => 0 < a i x)
    let U := V.filter (fun x => a i x < 0)
    let W := (V.filter (fun x => a i x = 0)) ∪
      ((L ×ˢ U).image fun z => (-a i z.2) • z.1 + a i z.1 • z.2)
    let D := fun x => C x ∧ a i x = 0
    have hD : ∀ x y : M, D x → D y → ∀ s t : K, 0 ≤ s → 0 ≤ t → D (s • x + t • y) := by
      intro x y hx hy s t hs ht
      exact ⟨hC x y hx.1 hy.1 s t hs ht, by simp [hx.2, hy.2]⟩
    have hw : ∀ w ∈ W, D w := by
      intro w hw'
      rcases mem_union.mp hw' with h'|h'
      · exact ⟨hv _ (mem_filter.mp h').1, (mem_filter.mp h').2⟩
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h'
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hx',hax⟩ := mem_filter.mp hx
      obtain ⟨hy',hay⟩ := mem_filter.mp hy
      exact ⟨hC x y (hv x hx') (hv y hy') _ _ (neg_nonneg.mpr hay.le) hax.le,
        by simp only [map_add, map_smul, smul_eq_mul]; ring⟩
    obtain ⟨p,hp⟩ := ih D hD (fun x hx hz => h x hx.1 (by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hx.2
      · exact hz j hj)) W hw
    let f : M →ₗ[K] K := b - ∑ j ∈ S, p j • a j
    have hf (x : M) : f x = b x - ∑ j ∈ S, p j * a j x := by
      simp [f, LinearMap.sum_apply]
    have hw' (w : M) (hw : w ∈ W) : f w ≤ 0 := by rw [hf]; exact sub_nonpos.mpr (hp w hw)
    let val := fun v => f v / a i v
    have bounds : ∀ l ∈ L.image val, ∀ r ∈ U.image val, l ≤ r := by
      intro l hl r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      have hcomb : f ((-a i y) • x + a i x • y) ≤ 0 :=
        hw' _ (mem_union_right _ (mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩))
      simp only [map_add, map_smul, smul_eq_mul] at hcomb
      have hax := (mem_filter.mp hx).2
      have hay := (mem_filter.mp hy).2
      unfold val
      rw [div_le_iff₀ hax, div_mul_eq_mul_div, le_div_iff_of_neg hay]
      linarith
    obtain ⟨c,hlo,hhi⟩ := sandwich bounds
    refine ⟨Function.update p i c, ?_⟩
    intro v hv'
    have hf' : f v ≤ c * a i v := by
      rcases lt_trichotomy (a i v) 0 with h'|h'|h'
      · exact (le_div_iff_of_neg h').mp (hhi _ (mem_image_of_mem val (mem_filter.mpr ⟨hv',h'⟩)))
      · rw [h', mul_zero]; exact hw' _ (mem_union_left _ (mem_filter.mpr ⟨hv',h'⟩))
      · exact (div_le_iff₀ h').mp (hlo _ (mem_image_of_mem val (mem_filter.mpr ⟨hv',h'⟩)))
    rw [hf] at hf'
    rw [sum_insert hi, Function.update_self]
    apply (sub_le_iff_le_add.mp hf').trans_eq
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

variable {A G : Type} [Fintype A] [Fintype G]

private abbrev Trial (A G K : Type) := (A → G → K) × (A → K) × K

private def system (u xs : A → G → K) : A ⊕ G ⊕ A → Trial A G K →ₗ[K] K
  | .inl i => {
      toFun := fun v => ∑ j, v.1 i j - v.2.2
      map_add' := by intros; simp [sum_add_distrib]; ring
      map_smul' := by intros; simp [mul_sub, mul_sum] }
  | .inr (.inl j) => {
      toFun := fun v => ∑ i, v.1 i j - v.2.2
      map_add' := by intros; simp [sum_add_distrib]; ring
      map_smul' := by intros; simp [mul_sub, mul_sum] }
  | .inr (.inr i) => {
      toFun := fun v => v.2.1 i - ∑ j, u i j * v.1 i j + v.2.2 * ∑ j, u i j * xs i j
      map_add' := by intros; simp [sum_add_distrib, mul_add, add_mul]; ring
      map_smul' := by
        intro r v
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_add, mul_sub, mul_sum, mul_assoc]
        simp only [mul_left_comm _ r] }

private def objective (A G K : Type) [Fintype A] [Field K] : Trial A G K →ₗ[K] K where
  toFun v := ∑ i, v.2.1 i
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

set_option maxHeartbeats 1000000

private theorem dual (u xs : A → G → K)
    (hr : ∀ i, ∑ j, xs i j = 1) (hc : ∀ j, ∑ i, xs i j = 1) (hx : ∀ i j, 0 ≤ xs i j)
    (hpo : ¬ ∃ y : A → G → K, (∀ i, ∑ j, y i j = 1) ∧ (∀ j, ∑ i, y i j = 1) ∧
      (∀ i j, 0 ≤ y i j) ∧ (∀ i, ∑ j, u i j * xs i j ≤ ∑ j, u i j * y i j) ∧
      ∃ i, ∑ j, u i j * xs i j < ∑ j, u i j * y i j) :
    ∃ (α q : A → K) (p : G → K), (∀ i, 1 ≤ α i) ∧ (∀ i j, α i * u i j ≤ q i + p j) ∧
      ∑ i, q i + ∑ j, p j ≤ ∑ i, α i * ∑ j, u i j * xs i j := by
  classical
  let C := fun v : Trial A G K => 0 ≤ v
  have hC : ∀ x y : Trial A G K, C x → C y → ∀ s t : K, 0 ≤ s → 0 ≤ t → C (s • x + t • y) := by
    intro x y hx hy s t hs ht
    exact ⟨fun i j => add_nonneg (mul_nonneg hs (hx.1 i j)) (mul_nonneg ht (hy.1 i j)),
      fun i => add_nonneg (mul_nonneg hs (hx.2.1 i)) (mul_nonneg ht (hy.2.1 i)),
      add_nonneg (mul_nonneg hs hx.2.2) (mul_nonneg ht hy.2.2)⟩
  have h : ∀ v, C v → (∀ j ∈ univ, system u xs j v = 0) → objective A G K v ≤ 0 := by
    rintro ⟨w,z,t⟩ ⟨hw,hz,ht⟩ hsys
    change 0 ≤ t at ht
    change (∀ i, 0 ≤ z i) at hz
    change (∀ i j, 0 ≤ w i j) at hw
    change ∑ i, z i ≤ 0
    by_contra! hpos
    have hr' (i : A) : ∑ j, w i j = t := sub_eq_zero.mp (hsys (.inl i) (mem_univ _))
    have hc' (j : G) : ∑ i, w i j = t := sub_eq_zero.mp (hsys (.inr (.inl j)) (mem_univ _))
    have hz' (i : A) : z i - ∑ j, u i j * w i j + t * ∑ j, u i j * xs i j = 0 :=
      hsys (.inr (.inr i)) (mem_univ _)
    have ht' : 0 < 1 + t := by positivity
    let y : A → G → K := fun i j => (xs i j + w i j) / (1 + t)
    have hu (i : A) : ∑ j, u i j * y i j = ∑ j, u i j * xs i j + z i / (1 + t) := by
      simp only [y, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
      field_simp
      linarith [hz' i]
    obtain ⟨i,hi⟩ : ∃ i, 0 < z i := by
      by_contra! hz'
      exact hpos.not_ge (sum_nonpos fun i _ => hz' i)
    apply hpo
    refine ⟨y, fun i => ?_, fun j => ?_, fun i j => div_nonneg (add_nonneg (hx i j) (hw i j)) ht'.le,
      fun i => ?_, i, ?_⟩
    · simp only [y, ← sum_div, sum_add_distrib, hr, hr', div_self ht'.ne']
    · simp only [y, ← sum_div, sum_add_distrib, hc, hc', div_self ht'.ne']
    · rw [hu]; exact le_add_of_nonneg_right (div_nonneg (hz i) ht'.le)
    · rw [hu]; exact lt_add_of_pos_right _ (div_pos hi ht')
  let ray : A × G → Trial A G K := fun ij =>
    (fun i j => if i = ij.1 then if j = ij.2 then 1 else 0 else 0, 0, 0)
  let gain : A → Trial A G K := fun i => (0, (fun r => if r = i then 1 else 0), 0)
  let time : Trial A G K := (0,0,1)
  let V := insert time ((univ.image ray) ∪ (univ.image gain))
  have hv : ∀ v ∈ V, C v := by
    intro v hv'
    rcases mem_insert.mp hv' with rfl|h'
    · exact ⟨le_rfl, le_rfl, zero_le_one⟩
    rcases mem_union.mp h' with h'|h'
    · obtain ⟨⟨i,j⟩, -, rfl⟩ := mem_image.mp h'
      exact ⟨fun r c => by simp only [ray]; split_ifs <;> simp, le_rfl, le_rfl⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.mp h'
      exact ⟨le_rfl, fun r => by simp only [gain]; split <;> simp, le_rfl⟩
  obtain ⟨d, hd⟩ := eliminate (system u xs) (objective A G K) C hC univ h V hv
  let α := fun i => d (.inr (.inr i))
  let q := fun i => d (.inl i)
  let p := fun j => d (.inr (.inl j))
  refine ⟨α,q,p,?_,?_,?_⟩
  · intro i
    have hi := hd (gain i) (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem gain (mem_univ _))))
    simpa [α, Fintype.sum_sum_type, gain, objective, system] using hi
  · intro i j
    have hij := hd (ray (i,j)) (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem ray (mem_univ _))))
    simp [Fintype.sum_sum_type, ray, objective, system] at hij
    unfold α q p
    linarith
  · have ht := hd time (mem_insert_self _ _)
    simp [Fintype.sum_sum_type, time, objective, system] at ht
    unfold q p α
    linarith

theorem welfare_upper (u x : A → G → ℝ) (α q : A → ℝ) (p : G → ℝ)
    (hx : IsFracPerfectMatching x)
    (h : ∀ i j, α i * u i j ≤ q i + p j) :
    weightedWelfare α u x ≤ ∑ i, q i + ∑ j, p j := by
  unfold weightedWelfare
  calc
    _ ≤ ∑ i, ∑ j, (q i + p j) * x i j := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun j _ => by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h i j) (hx.2.2 i j)
    _ = _ := by
      simp only [add_mul, sum_add_distrib, ← mul_sum, hx.1, mul_one]
      congr 1
      rw [sum_comm]
      simp [← mul_sum, hx.2.1]

theorem dual_real (u xs : A → G → ℝ) (hx : IsFracPerfectMatching xs) (hpo : IsParetoOptimal u xs) :
    ∃ (α q : A → ℝ) (p : G → ℝ), (∀ i, 1 ≤ α i) ∧ (∀ i j, α i * u i j ≤ q i + p j) ∧
      ∑ i, q i + ∑ j, p j ≤ weightedWelfare α u xs := by
  apply dual u xs hx.1 hx.2.1 hx.2.2
  rintro ⟨y, hr, hc, hy, hw, hs⟩
  exact hpo ⟨y, ⟨hr,hc,hy⟩, hw, hs⟩

private lemma chain_lower {n : ℕ} {a b v : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    {e : ℝ} (he : 0 < e) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hv : v ∈ interpChain σ e a b) (j : Fin n) : 0 ≤ v j := by
  unfold interpChain at hv
  replace hv := List.dropLast_subset _ hv
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hm
  dsimp
  split
  · exact hb _
  split
  · unfold stepValue
    split
    · rename_i h
      unfold stepCount at h
      have hlt := (lt_div_iff₀ he).mp (Nat.lt_ceil.mp h)
      split
      · exact add_nonneg (ha j) (by positivity)
      · rename_i hle
        rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))] at hlt
        linarith [hb j]
    · exact hb _
  · exact ha _

theorem util_nonneg {n : ℕ} (P : ModParams n) (had : P.Admissible) : ∀ i j, 0 ≤ P.util i j := by
  have hu : ∀ i j, 0 ≤ P.u i j := fun i j => (had.2.1 i j).1
  have hd : 0 ≤ P.d := had.2.2.2.2.2.2.2
  rintro (⟨i,r⟩|(l|r)) (⟨j,c⟩|z)
  · exact hu i j
  · exact zero_le_two
  · change 0 ≤ P.interp.get l j
    generalize hv : P.interp.get l = v
    have hm : v ∈ P.interp := hv ▸ List.get_mem _ _
    unfold ModParams.interp interpVectors at hm
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨i', -, hi'⟩ := List.mem_flatMap.mp hi
    split at hi' <;> exact chain_lower _ had.2.2.2.2.1 (hu _) (hu _) hi' j
  · exact zero_le_two
  · exact hd
  · exact hd

private theorem context_of_cert {n : ℕ} (P : ModParams n) (had : P.Admissible)
    (x : P.Agent → P.Good → ℝ) (hx : IsFracPerfectMatching x)
    (hef : IsEnvyFree P.util x) (hpo : IsParetoOptimal P.util x)
    (α : P.Agent → ℝ) (p : P.Good → ℝ) (q : P.Agent → ℝ)
    (ha : ∀ i, 0 < α i) (hp : ∀ j, 0 ≤ p j) (hq : ∀ i, 0 ≤ q i)
    (hf : ∀ i j, α i * P.util i j ≤ q i + p j)
    (he : ∑ i, q i + ∑ j, p j ≤ weightedWelfare α P.util x) :
    P.IsStep2Context x α p q :=
  ⟨had,hx,hef,hpo,ha,fun y hy => (welfare_upper _ y α q p hy hf).trans he,
    ⟨hf,fun p' q' hf' => he.trans (welfare_upper _ x α q' p' hx hf')⟩,hp,hq⟩

theorem step2_exists {n : ℕ} (P : ModParams n) (hn : 2 ≤ n) (had : P.Admissible)
    (x : P.Agent → P.Good → ℝ) (hx : IsFracPerfectMatching x)
    (hef : IsEnvyFree P.util x) (hpo : IsParetoOptimal P.util x) :
    ∃ (α : P.Agent → ℝ) (p : P.Good → ℝ) (q : P.Agent → ℝ),
      P.IsStep2Context x α p q ∧ P.IsRescaled x α q := by
  classical
  obtain ⟨α,q₀,p₀,ha₀,hf₀,he₀⟩ := dual_real _ x hx hpo
  have ha (i) : 0 < α i := zero_lt_one.trans_le (ha₀ i)
  have hg : (univ : Finset P.Good).Nonempty :=
    ⟨.inl (⟨0,had.1⟩, ⟨0,had.2.2.1⟩), mem_univ _⟩
  obtain ⟨j₀, -, hj₀⟩ := exists_min_image univ p₀ hg
  let q := fun i => q₀ i + p₀ j₀
  let p := fun j => p₀ j - p₀ j₀
  have hq (i) : 0 ≤ q i :=
    (mul_nonneg (ha i).le (util_nonneg P had i j₀)).trans (hf₀ i j₀)
  have hp (j) : 0 ≤ p j := sub_nonneg.mpr (hj₀ j (mem_univ _))
  have hf (i j) : α i * P.util i j ≤ q i + p j := by
    unfold q p; linarith [hf₀ i j]
  have he : ∑ i, q i + ∑ j, p j ≤ weightedWelfare α P.util x := by
    simp only [q, p, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, (lemma_12 P had).1]
    linarith
  have hC := context_of_cert P had x hx hef hpo α p q ha hp hq hf he
  obtain ⟨i₀,hi₀,hb₀⟩ := lemma_16 P x α p q hC hn
  let S := univ.filter (fun i => ¬ P.IsDummy i)
  obtain ⟨m, hm, hmax⟩ := exists_max_image S (P.budget x α q)
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hb : 0 < P.budget x α q m :=
    hb₀.trans_le (hmax i₀ (mem_filter.mpr ⟨mem_univ _, hi₀⟩))
  let c := (P.budget x α q m)⁻¹
  have hcp : 0 < c := inv_pos.mpr hb
  let a' := fun i => c * α i
  let p' := fun j => c * p j
  let q' := fun i => c * q i
  refine ⟨a',p',q',context_of_cert P had x hx hef hpo a' p' q'
    (fun i => mul_pos hcp (ha i)) (fun j => mul_nonneg hcp.le (hp j))
    (fun i => mul_nonneg hcp.le (hq i)) ?_ ?_, ?_⟩
  · intro i j
    unfold a' p' q'
    rw [mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hf i j) hcp.le
  · unfold a' p' q' weightedWelfare
    simp only [mul_assoc, ← mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left he hcp.le
  · have eq (i) : P.budget x a' q' i = c * P.budget x α q i := by
      simp only [ModParams.budget, a', q', mul_sub, mul_assoc]
    have h1 : c * P.budget x α q m = 1 := inv_mul_cancel₀ hb.ne'
    refine ⟨fun i hi => ?_, m, (mem_filter.mp hm).2, (eq m).trans h1⟩
    rw [eq]
    exact (mul_le_mul_of_nonneg_left
      (hmax i (mem_filter.mpr ⟨mem_univ _, hi⟩)) hcp.le).trans_eq h1

private lemma block {n k : ℕ} {E : Type} [Fintype E] (hk : 0 < (k:ℝ)) (hn : 0 < (n:ℝ))
    (he : Fintype.card E ≤ k / n)
    (w : Fin k → ((Fin n × Fin k) ⊕ E) → ℝ) (hw : ∀ c g, 0 ≤ w c g)
    (row : ∀ c, ∑ g, w c g = 1) (col : ∀ z, ∑ c, w c (.inr z) ≤ 1) :
    1 - 1/(n:ℝ) ≤ ∑ j : Fin n, (1/(k:ℝ)) * ∑ c, ∑ r, w c (.inl (j,r)) ∧
    ∑ j : Fin n, (1/(k:ℝ)) * ∑ c, ∑ r, w c (.inl (j,r)) ≤ 1 := by
  have ht := congrArg (fun f : Fin k → ℝ => ∑ c, f c) (funext row)
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at ht
  have hl : 0 ≤ ∑ c, ∑ z, w c (.inr z) :=
    sum_nonneg fun c _ => sum_nonneg fun z _ => hw _ _
  have hu : ∑ c, ∑ z, w c (.inr z) ≤ (k:ℝ)/n := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _z : E, (1:ℝ) := sum_le_sum fun z _ => col z
      _ = (Fintype.card E : ℝ) := by simp
      _ ≤ (k:ℝ)/n := (le_div_iff₀ hn).mpr (by exact_mod_cast
        ((Nat.mul_le_mul_right n he).trans (Nat.div_mul_le_self k n)))
  rw [← mul_sum, sum_comm, one_div (k:ℝ)]
  constructor
  · rw [le_inv_mul_iff₀ hk, mul_sub, mul_one, ← mul_div_assoc, mul_one]
    linarith
  · rw [inv_mul_le_iff₀ hk]; linarith

private lemma partialBlock {n k : ℕ} {E : Type} [Fintype E]
    (w : ((Fin n × Fin k) ⊕ E) → ℝ) (hw : ∀ g, 0 ≤ w g) (h : ∑ g, w g = 1)
    (i : Fin n) : ∑ c, w (.inl (i,c)) ≤ 1 := by
  rw [← h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact (single_le_sum (f := fun j => ∑ c, w (.inl (j,c)))
    (fun _ _ => sum_nonneg fun _ _ => hw _) (mem_univ i)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => hw _))


theorem contract_cert {n : ℕ} (P : ModParams n) (hn : 4 ≤ n) (had : P.Admissible)
    (hε : P.ε ≤ 1 / (5 * (n : ℝ) ^ 5)) (x : P.Agent → P.Good → ℝ)
    (hx : IsFracPerfectMatching x) (hef : IsEnvyFree P.util x) (hpo : IsParetoOptimal P.util x) :
    ∃ a r : Fin n → ℝ, (∀ i, 1 / 4 ≤ a i ∧ a i ≤ 5 * (n : ℝ)^2) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 10 * (n : ℝ)^2) ∧
      (∀ i, ∑ j, r j * P.xhat x i j ≤ 1) ∧
      ∀ i j, 1 + a i * (P.u i j - (∑ l, P.u i l * P.xhat x i l) - 6 / (n : ℝ)) ≤ r j := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨α,p,q,hC,hR⟩ := step2_exists P hn2 had x hx hef hpo
  obtain ⟨hr,hc,hx⟩ := hx
  obtain ⟨_, _, _, _, ha, _, ⟨hf, _⟩, hp, hq⟩ := id hC
  have hn : 0 < (n:ℝ) := by exact_mod_cast had.1
  have hk : 0 < (P.k:ℝ) := by exact_mod_cast had.2.2.1
  let c₀ : Fin P.k := ⟨0, had.2.2.1⟩
  have price (j : Fin n) (c : Fin P.k) : P.phat p j = p (.inl (j,c)) := by
    unfold ModParams.phat
    have h (r : Fin P.k) : p (.inl (j,r)) = p (.inl (j,c)) := by
      apply lemma_14 P x α p q hC
      rintro (⟨_,_⟩|(_|_)) <;> rfl
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have avg (i : Fin n) (w : Fin n → ℝ) :
      ∑ j, w j * P.xhat x i j =
      1/(P.k:ℝ) * ∑ c, ∑ j, ∑ r, w j * x (.inl (i,c)) (.inl (j,r)) := by
    rw [sum_comm (f := fun c j => ∑ r, w j * x (.inl (i,c)) (.inl (j,r))), Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold ModParams.xhat
    rw [mul_left_comm]
    simp only [Finset.mul_sum]
  have rows (i : Fin n) : 1 - 1/(n:ℝ) ≤ ∑ j, P.xhat x i j ∧ ∑ j, P.xhat x i j ≤ 1 := by
    apply block hk hn (E := Fin (P.k/n)) (by simp) (fun c => x (.inl (i,c)))
      (fun _ _ => hx _ _) (fun _ => hr _)
    exact fun z => partialBlock (fun a => x a (.inr z)) (fun _ => hx _ _) (hc _) i
  let U (i : Fin n) (c : Fin P.k) := ∑ g, P.util (.inl (i,c)) g * x (.inl (i,c)) g
  have hne : (univ : Finset (Fin P.k)).Nonempty := ⟨c₀, mem_univ _⟩
  choose c _ hmin using (fun i => exists_min_image univ (U i) hne)
  let z : Fin n → P.Agent := fun i => .inl (i,c i)
  have hnd (i) : ¬ P.IsDummy (z i) := by simp [z, ModParams.IsDummy]
  have low (i : Fin n) : 1 - 1/(n : ℝ) ≤ P.budget x α q (z i) := by
    obtain ⟨b, hb, hb'⟩ := hR.2
    have hbnd := (le_abs_self _).trans (lemma_23 P x α p q hC hR b (z i) hb (hnd i))
    rw [hb'] at hbnd
    have hs : 5 * P.ε * (n:ℝ)^4 ≤ 1/(n:ℝ) := by
      calc
        _ ≤ 5 * (1/(5*(n:ℝ)^5)) * (n:ℝ)^4 := by gcongr
        _ = _ := by field_simp
    linarith
  have alow (i) : 1/4 ≤ α (z i) := by
    have h := low i
    unfold ModParams.budget at h
    have h1 : (1:ℝ)/n ≤ 1/4 := by gcongr
    have hu := (lemma_15 P x α p q hC hn2 (z i) (hnd i)).1
    linarith only [h, h1, hq (z i), mul_le_mul_of_nonneg_left hu (ha (z i)).le]
  have ahigh (i) := lemma_18 P x α p q hC hR hn2 (z i) (hnd i)
  let r := fun j => min (P.phat p j) (10 * (n:ℝ)^2)
  refine ⟨fun i => α (z i), r, fun i => ⟨alow i, ahigh i⟩,
    fun j => ⟨le_min (by rw [price j c₀]; exact hp _) (by positivity), min_le_right _ _⟩, ?_, ?_⟩
  · intro i
    rw [avg]
    rw [one_div, inv_mul_le_iff₀ hk, mul_one]
    refine le_trans (b := ∑ _ : Fin P.k, (1:ℝ)) (sum_le_sum ?_) (by simp)
    intro c _
    let a : P.Agent := .inl (i,c)
    have hcost := (lemma_13 P x α p q hC a).2.2.2.1.trans
      (hR.1 a (by simp [a, ModParams.IsDummy]))
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hcost
    refine le_trans ?_ ((le_add_of_nonneg_right (sum_nonneg (fun z _ =>
      mul_nonneg (hp (.inr z)) (hx a (.inr z))))).trans hcost)
    apply sum_le_sum
    intro j _
    apply sum_le_sum
    intro d _
    apply mul_le_mul_of_nonneg_right _ (hx _ _)
    exact (min_le_left _ _).trans_eq (price j d)
  · intro i j
    have bound (d : Fin P.k) : U i (c i) - 2 ≤
        ∑ l, ∑ g, (P.u i l - 2) * x (.inl (i,d)) (.inl (l,g)) := by
      let a : P.Agent := .inl (i,d)
      have h : U i (c i) - 2 ≤ ∑ g, (P.util a g - 2) * x a g := by
        simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum, hr a, mul_one]
        exact sub_le_sub (hmin i d (mem_univ _)) le_rfl
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
      simpa [a, ModParams.util] using h
    have hsum := sum_le_sum (s := univ) (fun d _ => bound d)
    have hfinal : U i (c i) - 2 ≤ ∑ l, (P.u i l - 2) * P.xhat x i l := by
      rw [avg, one_div, le_inv_mul_iff₀ hk]
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
    simp only [sub_mul, sum_sub_distrib, ← Finset.mul_sum] at hfinal
    let w := ∑ l, P.u i l * P.xhat x i l
    have hloss : U i (c i) ≤ w + 2 / (n:ℝ) := by
      rw [show (2:ℝ)/n = 2*(1/n) by ring]
      unfold w
      linarith only [hfinal, (rows i).1]
    have hw : 0 ≤ w := sum_nonneg fun l _ => mul_nonneg (had.2.1 i l).1
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hx _ _))
    change 1 + α (z i) * (P.u i j - w - 6 / (n:ℝ)) ≤ min _ _
    apply le_min
    · rw [price j c₀]
      have hb : 1 - 1 / (n:ℝ) ≤ α (z i) * U i (c i) - q (z i) := low i
      have hd : α (z i) * P.u i j ≤ q (z i) + p (.inl (j,c₀)) := hf (z i) (.inl (j,c₀))
      have hb' : 1 / (n:ℝ) ≤ α (z i) * (4 / (n:ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith only [alow i]) hn.le
      have h6 : (6:ℝ) / n = 2 / (n:ℝ) + 4 / (n:ℝ) := by ring
      rw [h6]
      linarith only [hb, hd, hb', mul_le_mul_of_nonneg_left hloss (ha (z i)).le]
    · have hu : P.u i j - w - 6 / (n:ℝ) ≤ 1 :=
        ((sub_le_self _ (by positivity)).trans (sub_le_self _ hw)).trans (had.2.1 i j).2
      have hn' : (4:ℝ)^2 ≤ (n:ℝ)^2 := by gcongr
      linarith only [hn', ahigh i, mul_le_of_le_one_right (ha (z i)).le hu]

end CMWeights

theorem solution {n : ℕ} (P : ModParams n) (hn : 4 ≤ n) (had : P.Admissible)
    (hε : P.ε ≤ 1 / (5 * (n : ℝ) ^ 5)) (x : P.Agent → P.Good → ℝ)
    (hx : IsFracPerfectMatching x) (hef : IsEnvyFree P.util x) (hpo : IsParetoOptimal P.util x) :
    (∃ (α : P.Agent → ℝ) (p : P.Good → ℝ) (q : P.Agent → ℝ),
      P.IsStep2Context x α p q ∧ P.IsRescaled x α q) ∧
    ∃ a r : Fin n → ℝ, (∀ i, 1 / 4 ≤ a i ∧ a i ≤ 5 * (n : ℝ)^2) ∧
      (∀ j, 0 ≤ r j ∧ r j ≤ 10 * (n : ℝ)^2) ∧
      (∀ i, ∑ j, r j * P.xhat x i j ≤ 1) ∧
      ∀ i j, 1 + a i * (P.u i j - (∑ l, P.u i l * P.xhat x i l) - 6 / (n : ℝ)) ≤ r j := by
  exact ⟨CMWeights.step2_exists P (by omega) had x hx hef hpo,
    CMWeights.contract_cert P hn had hε x hx hef hpo⟩
