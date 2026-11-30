-- Prove2me | solution 1 for BddExp3SUM.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-28T21:26:15.052289+00:00
-- url     : https://prove2.me/submissions/50c5ab89-f04d-4507-a097-c908d85d11a3

import Mathlib
import Definitions.hex_43.hex_67.Def_BddExp3SUM_Blocks
import Theorems.hex_5d.hex_13.Thm_BddExp3SUM_eq_6

namespace Sol_BX_lemma_6
open BddExp3SUM

/-- Elements of one block have the same `π`-label, so their `K`-difference lies in `B`. -/
theorem diff_mem {M r e k q p : ℕ} [NeZero M] (hp : p.Prime) (hpM : p ∣ M)
    (u : Fin (k + q) → Grp M r) (x y : Grp M r) (hxy : piHash hpM e u x = piHash hpM e u y) :
    KHash e u x - KHash e u y ∈ B M r e k q p := by
  have h0 : piHash hpM e u (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have := (eq_6 (e := e) hp hpM u).1 _ h0
  rwa [map_sub] at this

theorem B₁_le {M r e k q p : ℕ} {y : KTarget M r e k q} (hy : y ∈ B₁ M r e k q p) :
    y ∈ B M r e k q p := (AddSubgroup.mem_inf.1 hy).1

theorem B₂_le {M r e k q p : ℕ} {y : KTarget M r e k q} (hy : y ∈ B₂ M r e k q p) :
    y ∈ B M r e k q p := (AddSubgroup.mem_inf.1 hy).1

open Classical in
theorem entry_pos_iff {M r : ℕ} {T : Type*} [AddCommGroup T] (K : Grp M r →+ T)
    (z : Finset (Grp M r) → Grp M r) (A₁ A₂ A : AddSubgroup T) [Finite A]
    (b₂ b₃ : Finset (Grp M r)) (μ₁ : A₁) (μ₂ : A₂) :
    0 < supportEntry K z A₁ A₂ A (b₂, μ₁) (b₃, μ₂) ↔
      ∃ lam : A, (∃ x₂ ∈ b₂, K x₂ - K (z b₂) + (μ₁ : T) = lam) ∧
        (∃ x₃ ∈ b₃, -(K x₃ - K (z b₃)) - (μ₂ : T) = lam) := by
  letI := Fintype.ofFinite A
  unfold supportEntry supportX supportY
  rw [finsum_eq_sum_of_fintype]
  simp only [ite_zero_mul_ite_zero, mul_one]
  rw [Finset.sum_boole]
  simp only [Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ, true_and]

end Sol_BX_lemma_6

open BddExp3SUM in
theorem solution {M r n k q e p : ℕ} [NeZero M] {S U : Fin 3 → Finset (Grp M r)}
    (h : Cert M r n S U k q e p) (u : Fin (k + q) → Grp M r)
    (parts₂ parts₃ : Finset (Finset (Grp M r)))
    (hb₂ : IsBlockCut (piHash h.p_dvd e u) (U 1) (σ M n) parts₂)
    (hb₃ : IsBlockCut (piHash h.p_dvd e u) (U 2) (σ M n) parts₃)
    (z : Finset (Grp M r) → Grp M r) (hz₂ : ∀ b ∈ parts₂, z b ∈ b) (hz₃ : ∀ b ∈ parts₃, z b ∈ b) :
    let K := KHash e u
    let Pr := probes (piHash h.p_dvd e u) (U 0) parts₂ parts₃ z
    let A := B M r e k q p
    let A₁ := B₁ M r e k q p
    let A₂ := B₂ M r e k q p
    (∀ b ∈ parts₂ ∪ parts₃, ∀ x ∈ b, K x - K (z b) ∈ A) ∧
    (∀ Q ∈ Pr, wProbe K z Q ∈ A ∧
      ∃! v : A₁ × A₂, (v.1 : KTarget M r e k q) + v.2 = wProbe K z Q) ∧
    (∀ Q ∈ Pr, ∀ (μ₁ : A₁) (μ₂ : A₂), (μ₁ : KTarget M r e k q) + μ₂ = wProbe K z Q →
      (0 < supportEntry K z A₁ A₂ A (Q.2.1, μ₁) (Q.2.2, μ₂) ↔
        ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, K (Q.1 + x₂ + x₃) = 0)) ∧
    (∀ x₁ ∈ U 0, ∀ x₂ ∈ U 1, ∀ x₃ ∈ U 2, x₁ + x₂ + x₃ = 0 →
      ∃ b₂ ∈ parts₂, ∃ b₃ ∈ parts₃, x₂ ∈ b₂ ∧ x₃ ∈ b₃ ∧ (x₁, b₂, b₃) ∈ Pr ∧
        IsPositiveProbe K z A₁ A₂ A (x₁, b₂, b₃)) ∧
    ∀ Qs : Finset (Grp M r × Finset (Grp M r) × Finset (Grp M r)),
      (∀ Q ∈ Qs, Q ∈ Pr ∧ IsPositiveProbe K z A₁ A₂ A Q ∧
        ¬ ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, Q.1 + x₂ + x₃ = 0) →
      Qs.card ≤ countFalse U K := by
  intro K Pr A A₁ A₂
  have hp := h.p_prime
  have hpM := h.p_dvd
  set π := piHash hpM e u with hπ
  -- clause 1
  have c1 : ∀ b ∈ parts₂ ∪ parts₃, ∀ x ∈ b, K x - K (z b) ∈ A := by
    intro b hb x hx
    apply Sol_BX_lemma_6.diff_mem hp hpM
    rcases Finset.mem_union.1 hb with hb | hb
    · exact hb₂.same_label b hb x hx (z b) (hz₂ b hb)
    · exact hb₃.same_label b hb x hx (z b) (hz₃ b hb)
  have memPr : ∀ Q, Q ∈ Pr ↔ (Q.1 ∈ U 0 ∧ Q.2.1 ∈ parts₂ ∧ Q.2.2 ∈ parts₃) ∧
      π Q.1 + π (z Q.2.1) + π (z Q.2.2) = 0 := by
    intro Q
    simp only [Pr, probes, Finset.mem_filter, Finset.mem_product]
    rfl
  -- clause 2
  have c2 : ∀ Q ∈ Pr, wProbe K z Q ∈ A ∧
      ∃! v : A₁ × A₂, (v.1 : KTarget M r e k q) + v.2 = wProbe K z Q := by
    intro Q hQ
    have hQ' := (memPr Q).1 hQ
    have h0 : π (Q.1 + z Q.2.1 + z Q.2.2) = 0 := by rw [map_add, map_add]; exact hQ'.2
    have hw : wProbe K z Q ∈ A := by
      have := (eq_6 (e := e) hp hpM u).1 _ h0
      simpa only [wProbe, K, map_add] using this
    exact ⟨hw, (eq_6 (e := e) hp hpM u).2.2.2.2.2 _ hw⟩
  -- clause 3
  have c3 : ∀ Q ∈ Pr, ∀ (μ₁ : A₁) (μ₂ : A₂), (μ₁ : KTarget M r e k q) + μ₂ = wProbe K z Q →
      (0 < supportEntry K z A₁ A₂ A (Q.2.1, μ₁) (Q.2.2, μ₂) ↔
        ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, K (Q.1 + x₂ + x₃) = 0) := by
    intro Q hQ μ₁ μ₂ hw
    have hQ' := (memPr Q).1 hQ
    rw [Sol_BX_lemma_6.entry_pos_iff]
    simp only [wProbe] at hw
    constructor
    · rintro ⟨lam, ⟨x₂, hx₂, h₂⟩, ⟨x₃, hx₃, h₃⟩⟩
      refine ⟨x₂, hx₂, x₃, hx₃, ?_⟩
      have e1 : K (Q.1 + x₂ + x₃) =
          (K x₂ - K (z Q.2.1) + (μ₁ : KTarget M r e k q)) -
            (-(K x₃ - K (z Q.2.2)) - (μ₂ : KTarget M r e k q)) -
            ((μ₁ : KTarget M r e k q) + μ₂ - (K Q.1 + K (z Q.2.1) + K (z Q.2.2))) := by
        rw [map_add, map_add]; abel
      rw [e1, h₂, h₃, hw]; simp
    · rintro ⟨x₂, hx₂, x₃, hx₃, hK⟩
      have hmem : K x₂ - K (z Q.2.1) + (μ₁ : KTarget M r e k q) ∈ A :=
        add_mem (c1 _ (Finset.mem_union_left _ hQ'.1.2.1) _ hx₂) (Sol_BX_lemma_6.B₁_le μ₁.2)
      refine ⟨⟨_, hmem⟩, ⟨x₂, hx₂, rfl⟩, ⟨x₃, hx₃, ?_⟩⟩
      show _ = K x₂ - K (z Q.2.1) + (μ₁ : KTarget M r e k q)
      rw [← sub_eq_zero]
      have e1 : -(K x₃ - K (z Q.2.2)) - (μ₂ : KTarget M r e k q) -
          (K x₂ - K (z Q.2.1) + (μ₁ : KTarget M r e k q)) =
          ((K Q.1 + K (z Q.2.1) + K (z Q.2.2)) - ((μ₁ : KTarget M r e k q) + μ₂)) -
            K (Q.1 + x₂ + x₃) := by
        rw [map_add, map_add]; abel
      rw [e1, hK, hw]; simp
  -- clause 4
  have c4 : ∀ x₁ ∈ U 0, ∀ x₂ ∈ U 1, ∀ x₃ ∈ U 2, x₁ + x₂ + x₃ = 0 →
      ∃ b₂ ∈ parts₂, ∃ b₃ ∈ parts₃, x₂ ∈ b₂ ∧ x₃ ∈ b₃ ∧ (x₁, b₂, b₃) ∈ Pr ∧
        IsPositiveProbe K z A₁ A₂ A (x₁, b₂, b₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ hsum
    obtain ⟨b₂, hb₂m, hxb₂⟩ := hb₂.cover x₂ hx₂
    obtain ⟨b₃, hb₃m, hxb₃⟩ := hb₃.cover x₃ hx₃
    have hPr : (x₁, b₂, b₃) ∈ Pr := by
      rw [memPr]
      refine ⟨⟨hx₁, hb₂m, hb₃m⟩, ?_⟩
      have l2 : π (z b₂) = π x₂ := hb₂.same_label b₂ hb₂m _ (hz₂ b₂ hb₂m) x₂ hxb₂
      have l3 : π (z b₃) = π x₃ := hb₃.same_label b₃ hb₃m _ (hz₃ b₃ hb₃m) x₃ hxb₃
      show π x₁ + π (z b₂) + π (z b₃) = 0
      rw [l2, l3, ← map_add, ← map_add, hsum, map_zero]
    refine ⟨b₂, hb₂m, b₃, hb₃m, hxb₂, hxb₃, hPr, ?_⟩
    obtain ⟨⟨μ₁, μ₂⟩, hv, -⟩ := (c2 _ hPr).2
    refine ⟨μ₁, μ₂, hv, ?_⟩
    rw [c3 _ hPr μ₁ μ₂ hv]
    exact ⟨x₂, hxb₂, x₃, hxb₃, by rw [hsum, map_zero]⟩
  -- clause 5
  have c5 : ∀ Qs : Finset (Grp M r × Finset (Grp M r) × Finset (Grp M r)),
      (∀ Q ∈ Qs, Q ∈ Pr ∧ IsPositiveProbe K z A₁ A₂ A Q ∧
        ¬ ∃ x₂ ∈ Q.2.1, ∃ x₃ ∈ Q.2.2, Q.1 + x₂ + x₃ = 0) →
      Qs.card ≤ countFalse U K := by
    intro Qs hQs
    have hex : ∀ Q ∈ Qs, ∃ t : Grp M r × Grp M r, t.1 ∈ Q.2.1 ∧ t.2 ∈ Q.2.2 ∧
        K (Q.1 + t.1 + t.2) = 0 ∧ Q.1 + t.1 + t.2 ≠ 0 := by
      intro Q hQ
      obtain ⟨hPr, ⟨μ₁, μ₂, hw, hpos⟩, hno⟩ := hQs Q hQ
      obtain ⟨x₂, hx₂, x₃, hx₃, hK⟩ := (c3 Q hPr μ₁ μ₂ hw).1 hpos
      exact ⟨(x₂, x₃), hx₂, hx₃, hK, fun h0 => hno ⟨x₂, hx₂, x₃, hx₃, h0⟩⟩
    classical
    let f : Grp M r × Finset (Grp M r) × Finset (Grp M r) → Grp M r × Grp M r × Grp M r :=
      fun Q => if hQ : Q ∈ Qs then (Q.1, (Classical.choose (hex Q hQ)).1,
        (Classical.choose (hex Q hQ)).2) else (0, 0, 0)
    have hf : ∀ Q (hQ : Q ∈ Qs), f Q = (Q.1, (Classical.choose (hex Q hQ)).1,
        (Classical.choose (hex Q hQ)).2) := fun Q hQ => dif_pos hQ
    unfold countFalse
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro Q hQ
      have spec := Classical.choose_spec (hex Q hQ)
      have hQ' := (memPr Q).1 (hQs Q hQ).1
      rw [Finset.mem_coe, hf Q hQ]
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hQ'.1.1, hb₂.subset _ hQ'.1.2.1 spec.1, hb₃.subset _ hQ'.1.2.2 spec.2.1⟩,
        spec.2.2.2, spec.2.2.1⟩
    · intro Q hQ Q' hQ' hfe
      have spec := Classical.choose_spec (hex Q hQ)
      have spec' := Classical.choose_spec (hex Q' hQ')
      have m := (memPr Q).1 (hQs Q hQ).1
      have m' := (memPr Q').1 (hQs Q' hQ').1
      rw [hf Q hQ, hf Q' hQ'] at hfe
      simp only [Prod.mk.injEq] at hfe
      obtain ⟨h1, h2, h3⟩ := hfe
      have e2 : Q.2.1 = Q'.2.1 := by
        by_contra hne
        exact Finset.disjoint_left.1 (hb₂.disjoint _ m.1.2.1 _ m'.1.2.1 hne) spec.1
          (h2 ▸ spec'.1)
      have e3 : Q.2.2 = Q'.2.2 := by
        by_contra hne
        exact Finset.disjoint_left.1 (hb₃.disjoint _ m.1.2.2 _ m'.1.2.2 hne) spec.2.1
          (h3 ▸ spec'.2.1)
      exact Prod.ext h1 (Prod.ext e2 e3)
  exact ⟨c1, c2, c3, c4, c5⟩
