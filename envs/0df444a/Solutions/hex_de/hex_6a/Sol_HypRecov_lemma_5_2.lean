-- Prove2me | solution 1 for HypRecov.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:47.08615+00:00
-- url     : https://prove2.me/submissions/7dfdcbc9-b081-4826-b345-388238aa505f

import Mathlib
import Definitions.hex_fb.hex_c4.Def_HypRecov_crisp
import Definitions.hex_4d.hex_41.Def_HypRecov_twoSection
import Definitions.hex_ba.hex_f1.Def_HypRecov_Safe
import Definitions.hex_65.hex_cd.Def_HypRecov_envelope
import Definitions.hex_96.hex_5e.Def_HypRecov_heavyCore

open HypRecov

namespace HypRecov.FE

variable {n : ℕ}

lemma codeg_comm (J : Finset (Finset (Fin n))) (u v : Fin n) : codeg J u v = codeg J v u := by
  unfold codeg
  congr 1
  ext e
  simp [and_comm]

lemma avail_symm {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ} {u v : Fin n}
    (h : avail J P₀ M u v) : avail J P₀ M v u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [codeg_comm] at h3 h4
  exact ⟨Ne.symm h1, Ne.symm h2, h3, h4⟩

/-- Every residual edge containing a crossing pair `xy` is a boundary edge containing `x`. -/
lemma codeg_le_deg (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) {x y : Fin n}
    (hxy : ¬ (x ∈ S ↔ y ∈ S)) :
    codeg J x y ≤ ((bdry J S).filter (fun e => x ∈ e)).card := by
  unfold codeg
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, bdry] at he ⊢
  refine ⟨⟨he.1, ?_, ?_⟩, he.2.1⟩
  · by_cases hx : x ∈ S
    · exact ⟨x, Finset.mem_inter.2 ⟨he.2.1, hx⟩⟩
    · exact ⟨y, Finset.mem_inter.2 ⟨he.2.2, by tauto⟩⟩
  · by_cases hx : x ∈ S
    · exact ⟨y, Finset.mem_sdiff.2 ⟨he.2.2, by tauto⟩⟩
    · exact ⟨x, Finset.mem_sdiff.2 ⟨he.2.1, hx⟩⟩

lemma codeg_pos {J : Finset (Finset (Fin n))} {e : Finset (Fin n)} (he : e ∈ J) {x y : Fin n}
    (hx : x ∈ e) (hy : y ∈ e) : 1 ≤ codeg J x y := by
  unfold codeg
  exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hx, hy⟩⟩

lemma not_heavy {J : Finset (Finset (Fin n))} {S : Finset (Fin n)} {M : ℕ} {x : Fin n} :
    x ∉ heavyCore J S M ↔ ((bdry J S).filter (fun e => x ∈ e)).card < M := by
  simp [heavyCore]

lemma mem_heavy {J : Finset (Finset (Fin n))} {S : Finset (Fin n)} {M : ℕ} {x : Fin n} :
    x ∈ heavyCore J S M ↔ M ≤ ((bdry J S).filter (fun e => x ∈ e)).card := by
  simp [heavyCore]

/-- A light vertex `x` of a boundary edge and a member `y` on the other shore form an available
pair. -/
lemma avail_of_light {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n} {M : ℕ}
    (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k)
    {e : Finset (Fin n)} (he : e ∈ J) {x y : Fin n} (hx : x ∈ e) (hy : y ∈ e)
    (hxy : ¬ (x ∈ S ↔ y ∈ S)) (hxl : x ∉ heavyCore J S M) : avail J P₀ M x y := by
  refine ⟨?_, fun h => hxy (hP₀ S hS x y h), codeg_pos he hx hy, ?_⟩
  · rintro rfl; exact hxy Iff.rfl
  · exact lt_of_le_of_lt (codeg_le_deg J S hxy) (not_heavy.1 hxl)

lemma known_sub (J : Finset (Finset (Fin n))) (P₀ : Fin n → Fin n) (M : ℕ) (e : Finset (Fin n)) :
    knownMembers J P₀ M e ⊆ e := by
  intro x hx
  simp only [knownMembers, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx.1

lemma mem_known {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ} {e : Finset (Fin n)}
    {x y : Fin n} (hx : x ∈ e) (hy : y ∈ e) (h : avail J P₀ M x y) :
    x ∈ knownMembers J P₀ M e := by
  simp only [knownMembers, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hx, y, hy, h⟩

/-- `P_e ⊆ e ⊆ U_e` for a residual edge. -/
lemma sub_envelope {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M : ℕ}
    {e : Finset (Fin n)} (he : e ∈ J) : e ⊆ envelope J P₀ M e := by
  intro v hv
  simp only [envelope, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p hp => ?_, ?_⟩
  · by_cases h : v = p
    · exact Or.inl h
    · exact Or.inr ⟨Ne.symm h, Or.inr (codeg_pos he (known_sub _ _ _ _ hp) hv)⟩
  · rintro ⟨p, hp, _, h⟩
    exact h ⟨known_sub _ _ _ _ hp, hv⟩

lemma opp_of_shore {S A : Finset (Fin n)} (hA : A = S ∨ A = Sᶜ) {x y : Fin n} (hx : x ∈ A)
    (hy : y ∉ A) : ¬ (x ∈ S ↔ y ∈ S) := by
  rcases hA with rfl | rfl
  · tauto
  · simp only [Finset.mem_compl] at hx hy; tauto

/-- Existence of a member on the opposite shore. -/
lemma exists_opp {J : Finset (Finset (Fin n))} {S e : Finset (Fin n)} (he : e ∈ bdry J S)
    (x : Fin n) : ∃ y ∈ e, ¬ (x ∈ S ↔ y ∈ S) := by
  simp only [bdry, Finset.mem_filter] at he
  obtain ⟨_, ⟨a, ha⟩, ⟨b, hb⟩⟩ := he
  rw [Finset.mem_inter] at ha
  rw [Finset.mem_sdiff] at hb
  by_cases hx : x ∈ S
  · exact ⟨b, hb.1, by tauto⟩
  · exact ⟨a, ha.1, by tauto⟩

/-- **Core of Lemma 5.1.** If the boundary edge `e` has a light vertex `x` on shore `A`, then
`U_e ∖ e ⊆ Z ∩ A`. -/
lemma envelope_sdiff_sub {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n} {M : ℕ}
    (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k) {e : Finset (Fin n)}
    (he : e ∈ bdry J S) {A : Finset (Fin n)} (hA : A = S ∨ A = Sᶜ) {x : Fin n} (hx : x ∈ e)
    (hxA : x ∈ A) (hxl : x ∉ heavyCore J S M) :
    envelope J P₀ M e \ e ⊆ heavyCore J S M ∩ A := by
  have heJ : e ∈ J := (Finset.mem_filter.1 he).1
  intro v hv
  rw [Finset.mem_sdiff] at hv
  obtain ⟨hvU, hve⟩ := hv
  simp only [envelope, Finset.mem_filter, Finset.mem_univ, true_and] at hvU
  obtain ⟨hU1, hU2⟩ := hvU
  -- any known member opposite `v` has codegree at least `M` with `v`
  have key : ∀ p ∈ knownMembers J P₀ M e, ¬ (p ∈ S ↔ v ∈ S) → M ≤ codeg J p v := by
    intro p hp hpv
    by_contra hlt
    push Not at hlt
    have hpe : p ∈ e := known_sub _ _ _ _ hp
    have hne : p ≠ v := by rintro rfl; exact hve hpe
    have hP : P₀ p ≠ P₀ v := fun h => hpv (hP₀ S hS p v h)
    have hc : 1 ≤ codeg J p v := by
      rcases hU1 p hp with h | ⟨_, h | h⟩
      · exact absurd h.symm hne
      · exact absurd h hP
      · exact h
    exact hU2 ⟨p, hp, ⟨hne, hP, hc, hlt⟩, fun h => hve h.2⟩
  obtain ⟨y, hy, hxy⟩ := exists_opp he x
  have hxP : x ∈ knownMembers J P₀ M e :=
    mem_known hx hy (avail_of_light hP₀ hS heJ hx hy hxy hxl)
  have hyP : y ∈ knownMembers J P₀ M e :=
    mem_known hy hx (avail_symm (avail_of_light hP₀ hS heJ hx hy hxy hxl))
  -- `v` lies on the shore of `x`
  have hvx : (x ∈ S ↔ v ∈ S) := by
    by_contra hxv
    have h1 := key x hxP hxv
    have h2 := codeg_le_deg J S hxv
    have h3 := not_heavy.1 hxl
    omega
  have hyv : ¬ (y ∈ S ↔ v ∈ S) := by tauto
  refine Finset.mem_inter.2 ⟨?_, ?_⟩
  · rw [mem_heavy]
    have h1 := key y hyP hyv
    rw [codeg_comm] at h1
    exact le_trans h1 (codeg_le_deg J S (by tauto))
  · rcases hA with rfl | rfl
    · exact hvx.1 hxA
    · rw [Finset.mem_compl] at hxA ⊢
      tauto

/-- If `e` has light vertices on both shores, its envelope is exact. -/
lemma envelope_eq_of_two_sides {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n}
    {M : ℕ} (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k) {e : Finset (Fin n)}
    (he : e ∈ bdry J S) {x y : Fin n} (hx : x ∈ e) (hxS : x ∈ S) (hxl : x ∉ heavyCore J S M)
    (hy : y ∈ e) (hyS : y ∉ S) (hyl : y ∉ heavyCore J S M) :
    envelope J P₀ M e = e := by
  have heJ : e ∈ J := (Finset.mem_filter.1 he).1
  refine Finset.Subset.antisymm ?_ (sub_envelope heJ)
  intro v hv
  by_contra hve
  have h1 := envelope_sdiff_sub hP₀ hS he (Or.inl rfl) hx hxS hxl
    (Finset.mem_sdiff.2 ⟨hv, hve⟩)
  have h2 := envelope_sdiff_sub hP₀ hS he (A := Sᶜ) (Or.inr rfl) hy
    (Finset.mem_compl.2 hyS) hyl (Finset.mem_sdiff.2 ⟨hv, hve⟩)
  rw [Finset.mem_inter] at h1 h2
  exact (Finset.mem_compl.1 h2.2) h1.2

lemma Mpow_pos (k : ℕ) : 0 < Mpow k := by
  unfold Mpow; positivity

lemma lt_two_Mpow (k : ℕ) : k - 1 < 2 * Mpow k := by
  unfold Mpow
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) k
  have h1 := Nat.one_le_two_pow (n := Nat.clog 2 k)
  have h2 := Nat.one_le_two_pow (n := Nat.clog 2 k - 1)
  rcases Nat.eq_zero_or_pos (Nat.clog 2 k) with h0 | h0
  · rw [h0] at h ⊢; simp at h ⊢; omega
  · have : 2 * 2 ^ (Nat.clog 2 k - 1) = 2 ^ Nat.clog 2 k := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- Degree sum: `∑_v d_F(v) = ∑_{e∈F} |e|`. -/
lemma sum_deg (F : Finset (Finset (Fin n))) :
    ∑ v, (F.filter (fun e => v ∈ e)).card = ∑ e ∈ F, e.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma heavy_card_mul_le (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) (M r : ℕ)
    (hE : ∀ e ∈ J, e.card = r) :
    (heavyCore J S M).card * M ≤ r * (bdry J S).card := by
  have h1 : (heavyCore J S M).card * M ≤
      ∑ v ∈ heavyCore J S M, ((bdry J S).filter (fun e => v ∈ e)).card := by
    rw [← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ (fun v hv => mem_heavy.1 hv)
  have h2 : ∑ v ∈ heavyCore J S M, ((bdry J S).filter (fun e => v ∈ e)).card ≤
      ∑ v, ((bdry J S).filter (fun e => v ∈ e)).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h3 : ∑ e ∈ bdry J S, e.card = r * (bdry J S).card := by
    have hb : ∀ e ∈ bdry J S, e.card = r := fun e he => hE e (Finset.mem_filter.1 he).1
    rw [Finset.sum_const_nat hb, mul_comm]
  rw [sum_deg] at h2
  omega

lemma heavy_isClique (J : Finset (Finset (Fin n))) (S : Finset (Fin n)) (M : ℕ)
    (ht : (bdry J S).card < 2 * M) :
    (twoSection J).IsClique (heavyCore J S M : Set (Fin n)) := by
  intro u hu v hv huv
  rw [Finset.mem_coe, mem_heavy] at hu hv
  refine ⟨huv, ?_⟩
  set Fu := (bdry J S).filter (fun e => u ∈ e)
  set Fv := (bdry J S).filter (fun e => v ∈ e)
  have hU : (Fu ∪ Fv).card ≤ (bdry J S).card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have := Finset.card_union_add_card_inter Fu Fv
  obtain ⟨e, he⟩ : (Fu ∩ Fv).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_inter] at he
  simp only [Fu, Fv, Finset.mem_filter] at he
  exact ⟨e, (Finset.mem_filter.1 he.1.1).1, he.1.2, he.2.2⟩


open Polynomial in
/-- **Cauchy-sum uniqueness.** If two equal-size vertex sets have equal Cauchy sums
`∑ (a - z_v)⁻¹` at more than `2 |e' ∖ e| - 1` distinct points avoiding the (distinct) poles,
then they coincide. (Clear denominators over `e △ e'`; the resulting polynomial has degree
`< |e △ e'|` and is nonzero at every pole of `e △ e'`.) -/
lemma cauchy_uniq {𝕜 : Type} [Field 𝕜] (z : Fin n → 𝕜) (hz : Function.Injective z)
    (pts : Finset 𝕜) (hpts : ∀ a ∈ pts, ∀ v, a ≠ z v)
    (e e' : Finset (Fin n)) (hcard : e'.card = e.card)
    (hlt : 2 * (e' \ e).card ≤ pts.card)
    (hsum : ∀ a ∈ pts, ∑ v ∈ e', (a - z v)⁻¹ = ∑ v ∈ e, (a - z v)⁻¹) : e' = e := by
  classical
  have hXY : (e \ e').card = (e' \ e).card := by
    have h1 := Finset.card_sdiff_add_card_inter e' e
    have h2 := Finset.card_sdiff_add_card_inter e e'
    rw [Finset.inter_comm] at h2
    omega
  by_cases hX : (e' \ e) = ∅
  · apply Finset.eq_of_subset_of_card_le
    · exact Finset.sdiff_eq_empty_iff_subset.1 hX
    · omega
  exfalso
  set W := (e' \ e) ∪ (e \ e') with hW
  have hdisj : Disjoint (e' \ e) (e \ e') := disjoint_sdiff_sdiff
  have hWcard : W.card = 2 * (e' \ e).card := by
    rw [Finset.card_union_of_disjoint hdisj, hXY]; ring
  have hWne : W.Nonempty := by
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hX
    exact ⟨v, Finset.mem_union_left _ hv⟩
  set s : Fin n → 𝕜 := fun v => if v ∈ e' then 1 else -1 with hs_def
  set Q : 𝕜[X] := ∑ v ∈ W, C (s v) * Lagrange.nodal (W.erase v) z with hQ_def
  have hdeg : Q.natDegree < pts.card := by
    have : Q.natDegree ≤ W.card - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro v hv
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem hv]
    have := hWne.card_pos
    omega
  have heval : ∀ a ∈ pts, Q.eval a = 0 := by
    intro a ha
    have hne : ∀ v, a - z v ≠ 0 := fun v => sub_ne_zero.2 (hpts a ha v)
    simp only [hQ_def, eval_finsetSum, eval_mul, eval_C, Lagrange.eval_nodal]
    have step : ∀ v ∈ W, s v * ∏ w ∈ W.erase v, (a - z w) =
        (∏ w ∈ W, (a - z w)) * (s v * (a - z v)⁻¹) := by
      intro v hv
      rw [← Finset.mul_prod_erase W (fun w => a - z w) hv]
      have := hne v
      field_simp
    rw [Finset.sum_congr rfl step, ← Finset.mul_sum]
    apply mul_eq_zero_of_right
    rw [Finset.sum_union hdisj]
    have hA : ∑ v ∈ e' \ e, s v * (a - z v)⁻¹ = ∑ v ∈ e' \ e, (a - z v)⁻¹ :=
      Finset.sum_congr rfl (fun v hv => by simp [hs_def, (Finset.mem_sdiff.1 hv).1])
    have hB : ∑ v ∈ e \ e', s v * (a - z v)⁻¹ = - ∑ v ∈ e \ e', (a - z v)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun v hv => by simp [hs_def, (Finset.mem_sdiff.1 hv).2])
    rw [hA, hB, ← sub_eq_add_neg, Finset.sum_sdiff_sub_sum_sdiff, hsum a ha, sub_self]
  have hQ : Q = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q pts heval hdeg
  obtain ⟨v0, hv0⟩ := hWne
  have h0 : Q.eval (z v0) = s v0 * ∏ w ∈ W.erase v0, (z v0 - z w) := by
    simp only [hQ_def, eval_finsetSum, eval_mul, eval_C, Lagrange.eval_nodal]
    rw [Finset.sum_eq_single v0]
    · intro v hv hvne
      rw [Finset.prod_eq_zero (i := v0) (Finset.mem_erase.2 ⟨Ne.symm hvne, hv0⟩) (sub_self _),
        mul_zero]
    · intro h; exact absurd hv0 h
  rw [hQ, eval_zero] at h0
  have hs : s v0 ≠ 0 := by simp only [hs_def]; split_ifs <;> norm_num
  have hp : ∏ w ∈ W.erase v0, (z v0 - z w) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro w hw
    exact sub_ne_zero.2 (fun h => (Finset.mem_erase.1 hw).1 (hz h).symm)
  exact mul_ne_zero hs hp h0.symm

/-- **Uniqueness from the completion test.** For a residual edge `e` passing (∗), any `r`-set `e'`
with `P_e ⊆ e' ⊆ U_e` whose Cauchy values agree with those of `e` at all available points equals
`e`. -/
lemma uniq_of_test {J : Finset (Finset (Fin n))} {P₀ : Fin n → Fin n} {M r : ℕ}
    {e : Finset (Fin n)} (heJ : e ∈ J) (her : e.card = r) (hT : CompletionTest r J P₀ M e)
    (𝕜 : Type) [Field 𝕜] (z : Fin n → 𝕜) (a : Finset (Fin n) → Fin 2 → 𝕜)
    (hz : Function.Injective z)
    (ha : Set.InjOn (fun p : Finset (Fin n) × Fin 2 => a p.1 p.2) {p | p.1.card = 2})
    (haz : ∀ f : Finset (Fin n), f.card = 2 → ∀ (ℓ : Fin 2) (v : Fin n), a f ℓ ≠ z v)
    (e' : Finset (Fin n)) (he'r : e'.card = r)
    (hP : knownMembers J P₀ M e ⊆ e') (hU : e' ⊆ envelope J P₀ M e)
    (hval : ∀ f ∈ e.powersetCard 2, (∃ u ∈ f, ∃ v ∈ f, avail J P₀ M u v) →
      ∀ ℓ : Fin 2, ∑ v ∈ e', (a f ℓ - z v)⁻¹ = ∑ v ∈ e, (a f ℓ - z v)⁻¹) : e' = e := by
  classical
  set Fp := (e.powersetCard 2).filter (fun f => ∃ u ∈ f, ∃ v ∈ f, avail J P₀ M u v) with hFp
  set pts := (Fp ×ˢ (Finset.univ : Finset (Fin 2))).image (fun p => a p.1 p.2) with hpts
  have hmem : ∀ p ∈ Fp ×ˢ (Finset.univ : Finset (Fin 2)),
      p.1 ∈ e.powersetCard 2 ∧ (∃ u ∈ p.1, ∃ v ∈ p.1, avail J P₀ M u v) := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact Finset.mem_filter.1 hp.1
  have hcardpts : pts.card = numPoints J P₀ M e := by
    rw [hpts, Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      numPoints, mul_comm]
    intro p hp q hq hpq
    exact ha (Finset.mem_powersetCard.1 (hmem p hp).1).2 (Finset.mem_powersetCard.1 (hmem q hq).1).2
      hpq
  have hUe := Finset.card_sdiff_add_card_eq_card (sub_envelope (P₀ := P₀) (M := M) heJ)
  have hPe := Finset.card_sdiff_add_card_eq_card (known_sub J P₀ M e)
  have h1 : (e' \ e).card ≤ (envelope J P₀ M e \ e).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hU le_rfl)
  have h2 : (e \ e').card ≤ (e \ knownMembers J P₀ M e).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff le_rfl hP)
  have hXY : (e \ e').card = (e' \ e).card := by
    have h1 := Finset.card_sdiff_add_card_inter e' e
    have h2 := Finset.card_sdiff_add_card_inter e e'
    rw [Finset.inter_comm] at h2
    omega
  have hT' := hT
  unfold CompletionTest at hT'
  have hmin : (e' \ e).card ≤ min (r - (knownMembers J P₀ M e).card)
      ((envelope J P₀ M e).card - r) := le_min (by omega) (by omega)
  refine cauchy_uniq z hz pts ?_ e e' (by omega) (by omega) ?_
  · intro x hx v
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact haz p.1 (Finset.mem_powersetCard.1 (hmem p hp).1).2 p.2 v
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact hval p.1 (hmem p hp).1 (hmem p hp).2 p.2

/-- **Lemma 5.2 (i), general form.** On a shore `A` with `|Z ∩ A| < r`, a boundary edge with a
light vertex in `A` passes the completion test (∗). -/
lemma test_of_small_shore {E J : Finset (Finset (Fin n))} {k : ℕ} {P₀ : Fin n → Fin n} {M r : ℕ}
    (hP₀ : Safe E k P₀) {S : Finset (Fin n)} (hS : cut E S < k) {A : Finset (Fin n)}
    (hA : A = S ∨ A = Sᶜ) (hZA : (heavyCore J S M ∩ A).card < r) {e : Finset (Fin n)}
    (he : e ∈ bdry J S) (her : e.card = r)
    (hx : ∃ x ∈ e, x ∈ A ∧ x ∉ heavyCore J S M) : CompletionTest r J P₀ M e := by
  classical
  have heJ : e ∈ J := (Finset.mem_filter.1 he).1
  obtain ⟨x, hx, hxA, hxl⟩ := hx
  unfold CompletionTest
  by_cases h2 : ∃ y ∈ e, y ∉ A ∧ y ∉ heavyCore J S M
  · obtain ⟨y, hy, hyA, hyl⟩ := h2
    have hUe : envelope J P₀ M e = e := by
      rcases hA with rfl | rfl
      · exact envelope_eq_of_two_sides hP₀ hS he hx hxA hxl hy hyA hyl
      · rw [Finset.mem_compl] at hxA hyA
        exact envelope_eq_of_two_sides hP₀ hS he hy (not_not.1 hyA) hyl hx hxA hxl
    rw [hUe, her]
    simp
  · push Not at h2
    set Z := heavyCore J S M with hZ
    set B := e \ A with hB
    set C := (e ∩ A).filter (fun v => v ∉ Z) with hC
    set Wz := (e ∩ A).filter (fun v => v ∈ Z) with hWz
    have hCpos : 1 ≤ C.card :=
      Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hx, hxA⟩, hxl⟩⟩
    obtain ⟨y, hy, hxy⟩ := exists_opp he x
    have hyA : y ∉ A := by
      rcases hA with rfl | rfl
      · tauto
      · rw [Finset.mem_compl] at hxA ⊢; tauto
    have hBpos : 1 ≤ B.card := Finset.card_pos.2 ⟨y, Finset.mem_sdiff.2 ⟨hy, hyA⟩⟩
    have hpairs : (C ×ˢ B).card ≤
        ((e.powersetCard 2).filter (fun f => ∃ u ∈ f, ∃ v ∈ f, avail J P₀ M u v)).card := by
      refine Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset (Fin n))) ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_product] at hp
        obtain ⟨hc, hb⟩ := hp
        rw [hC, Finset.mem_filter, Finset.mem_inter] at hc
        rw [hB, Finset.mem_sdiff] at hb
        have hopp := opp_of_shore hA hc.1.2 hb.2
        have hne : p.1 ≠ p.2 := by
          intro h; exact hb.2 (h ▸ hc.1.2)
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, Finset.card_pair hne⟩, p.1, by simp, p.2, by simp,
          avail_of_light hP₀ hS heJ hc.1.1 hb.1 hopp hc.2⟩
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        exacts [hc.1.1, hb.1]
      · intro p hp q hq hpq
        rw [Finset.mem_coe, Finset.mem_product] at hp hq
        have hpA : p.1 ∈ A := (Finset.mem_inter.1 (Finset.mem_filter.1 hp.1).1).2
        have hqA : q.1 ∈ A := (Finset.mem_inter.1 (Finset.mem_filter.1 hq.1).1).2
        have hpB : p.2 ∉ A := (Finset.mem_sdiff.1 hp.2).2
        have hqB : q.2 ∉ A := (Finset.mem_sdiff.1 hq.2).2
        simp only at hpq
        have e1 : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hpq]; simp
        have e2 : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← hpq]; simp
        rw [Finset.mem_insert, Finset.mem_singleton] at e1 e2
        refine Prod.ext ?_ ?_
        · rcases e1 with h | h
          · exact h
          · exact absurd (h ▸ hpA) hqB
        · rcases e2 with h | h
          · exact absurd (h ▸ hqA) hpB
          · exact h
    rw [Finset.card_product] at hpairs
    have hsub := envelope_sdiff_sub (P₀ := P₀) hP₀ hS he hA hx hxA hxl
    have h1 : (envelope J P₀ M e \ e).card ≤ ((Z ∩ A) \ e).card :=
      Finset.card_le_card (fun v hv => Finset.mem_sdiff.2 ⟨hsub hv, (Finset.mem_sdiff.1 hv).2⟩)
    have h2' := Finset.card_sdiff_add_card_eq_card (sub_envelope (P₀ := P₀) (M := M) heJ)
    have h3 := Finset.card_sdiff_add_card_inter (Z ∩ A) e
    have h3' : Wz.card ≤ ((Z ∩ A) ∩ e).card := by
      apply Finset.card_le_card
      intro v hv
      rw [hWz, Finset.mem_filter, Finset.mem_inter] at hv
      exact Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hv.2, hv.1.2⟩, hv.1.1⟩
    have h4 : B.card + (e ∩ A).card = e.card := Finset.card_sdiff_add_card_inter e A
    have h5 : Wz.card + C.card = (e ∩ A).card := Finset.card_filter_add_card_filter_not _
    have hbc : B.card + C.card ≤ C.card * B.card + 1 := by nlinarith
    have hnum : numPoints J P₀ M e =
        2 * ((e.powersetCard 2).filter (fun f => ∃ u ∈ f, ∃ v ∈ f, avail J P₀ M u v)).card := by
      rfl
    rw [hnum]
    generalize C.card * B.card = cb at hpairs hbc
    have : min (r - (knownMembers J P₀ M e).card) ((envelope J P₀ M e).card - r) ≤
        (envelope J P₀ M e).card - r := min_le_right _ _
    omega

end HypRecov.FE

theorem solution {n : ℕ} (E D : Finset (Finset (Fin n))) (r k : ℕ) (_hr : 2 ≤ r) (_hk : 3 ≤ k)
    (hE : ∀ e ∈ E, e.card = r) (_hD : D ⊆ E) (P₀ : Fin n → Fin n) (hP₀ : Safe E k P₀)
    (S : Finset (Fin n)) (hS : cut E S < k) (A : Finset (Fin n)) (hA : A = S ∨ A = Sᶜ)
    (hZA : (heavyCore (E \ D) S (Mpow k) ∩ A).card < r)
    (e : Finset (Fin n)) (he : e ∈ bdry (E \ D) S)
    (hx : ∃ x ∈ e, x ∈ A ∧ x ∉ heavyCore (E \ D) S (Mpow k)) :
    CompletionTest r (E \ D) P₀ (Mpow k) e ∧
    ∀ (𝕜 : Type) [Field 𝕜] (z : Fin n → 𝕜) (a : Finset (Fin n) → Fin 2 → 𝕜),
      Function.Injective z →
      Set.InjOn (fun p : Finset (Fin n) × Fin 2 => a p.1 p.2) {p | p.1.card = 2} →
      (∀ f : Finset (Fin n), f.card = 2 → ∀ (ℓ : Fin 2) (v : Fin n), a f ℓ ≠ z v) →
      ∀ e' : Finset (Fin n), e'.card = r →
        knownMembers (E \ D) P₀ (Mpow k) e ⊆ e' → e' ⊆ envelope (E \ D) P₀ (Mpow k) e →
        (∀ f ∈ e.powersetCard 2, (∃ u ∈ f, ∃ v ∈ f, avail (E \ D) P₀ (Mpow k) u v) →
          ∀ ℓ : Fin 2, ∑ v ∈ e', (a f ℓ - z v)⁻¹ = ∑ v ∈ e, (a f ℓ - z v)⁻¹) →
        e' = e := by
  have heJ : e ∈ E \ D := (Finset.mem_filter.1 he).1
  have her : e.card = r := hE e (Finset.mem_sdiff.1 heJ).1
  have hT := HypRecov.FE.test_of_small_shore hP₀ hS hA hZA he her hx
  refine ⟨hT, ?_⟩
  intro 𝕜 _ z a hz ha haz e' he'r hP hU hval
  exact HypRecov.FE.uniq_of_test heJ her hT 𝕜 z a hz ha haz e' he'r hP hU hval
