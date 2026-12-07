-- Prove2me | solution 1 for MatMulDS.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:30:40.074583+00:00
-- url     : https://prove2.me/submissions/5f8b3f45-a024-46e0-87f5-44f5d1eeb18e

import Mathlib
import Definitions.hex_b1.hex_98.Def_MatMulDS_IdentityData

set_option autoImplicit false

open Polynomial

namespace MMA2

theorem core {α P : Type} [Fintype α] [DecidableEq α] (Q : Finset P)
    (F : α → P → ℚ[X]) (G : P → α → ℚ[X]) (h : ℕ)
    (hd : ∀ a a', (X : ℚ[X]) ^ (h + 1) ∣
      (∑ p ∈ Q, F a p * G p a') - X ^ h * (if a = a' then 1 else 0)) :
    Fintype.card α ≤ Q.card := by
  classical
  let Fm : Matrix α Q ℚ[X] := fun a q => F a q.1
  let Gm : Matrix Q α ℚ[X] := fun q a => G q.1 a
  have hprod : ∀ a a', (Fm * Gm) a a' = ∑ p ∈ Q, F a p * G p a' := by
    intro a a'
    simp only [Matrix.mul_apply, Fm, Gm]
    exact Finset.sum_coe_sort Q (fun p => F a p * G p a')
  choose N hN using hd
  have hM : Fm * Gm = (X : ℚ[X]) ^ h • (1 + (X : ℚ[X]) • Matrix.of N) := by
    ext a a'
    rw [hprod]
    have := hN a a'
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.one_apply]
    rw [sub_eq_iff_eq_add] at this
    rw [this]; ring_nf
  have hdet1 : (1 + (X : ℚ[X]) • Matrix.of N).det ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : ℚ)) h0
    rw [show Polynomial.eval (0 : ℚ) = (Polynomial.evalRingHom (0 : ℚ) : ℚ[X] → ℚ) from rfl,
      RingHom.map_det] at h1
    have h2 : (RingHom.mapMatrix (Polynomial.evalRingHom (0 : ℚ)))
        (1 + (X : ℚ[X]) • Matrix.of N) = 1 := by
      ext a a'
      by_cases haa : a = a' <;> simp [Matrix.one_apply, haa]
    rw [h2, Matrix.det_one] at h1
    simp at h1
  have hdet : (Fm * Gm).det ≠ 0 := by
    rw [hM, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)) hdet1
  let K := FractionRing ℚ[X]
  let φ : ℚ[X] →+* K := algebraMap ℚ[X] K
  have hinj : Function.Injective φ := IsFractionRing.injective ℚ[X] K
  have hdetK : ((Fm * Gm).map φ).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    intro h0; exact hdet (hinj (by rw [h0, map_zero]))
  have hunit : IsUnit ((Fm * Gm).map φ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetK)
  have hrank := Matrix.rank_of_isUnit _ hunit
  rw [Matrix.map_mul] at hrank
  have h1 := Matrix.rank_mul_le_left (Fm.map φ) (Gm.map φ)
  have h2 := Matrix.rank_le_card_width (Fm.map φ)
  rw [hrank] at h1
  simpa using h1.trans h2

open MatMulDS

variable {I K J B P : Type} [Fintype I] [Fintype K] [Fintype J] [Fintype B] [Fintype P]
  [DecidableEq I] [DecidableEq K] [DecidableEq J] [DecidableEq B] [DecidableEq P]

theorem mem_leftVars (T : BlockTensor I K J B) (a : I × K) :
    a ∈ T.leftVars ↔ ∃ β, a.1 ∈ T.rows β ∧ a.2 ∈ T.mids β := by
  simp [BlockTensor.leftVars, Finset.mem_product]

theorem mem_rightVars (T : BlockTensor I K J B) (b : K × J) :
    b ∈ T.rightVars ↔ ∃ β, b.1 ∈ T.mids β ∧ b.2 ∈ T.cols β := by
  simp [BlockTensor.rightVars, Finset.mem_product]

theorem mem_outputs (T : BlockTensor I K J B) (o : I × J) :
    o ∈ T.outputs ↔ ∃ β, o.1 ∈ T.rows β ∧ o.2 ∈ T.cols β := by
  simp [BlockTensor.outputs, BlockTensor.blockOutputs, Finset.mem_product]

theorem ite_iff {R : Type} [Zero R] [One R] {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : R) else 0) = if q then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (mt h.mpr hp)]

theorem partX (T : BlockTensor I K J B) (D : IdentityData I K J P) (hD : D.Computes T) :
    T.leftVars.card ≤ Fintype.card P := by
  classical
  have hβ : ∀ a : T.leftVars, ∃ β, a.1.1 ∈ T.rows β ∧ a.1.2 ∈ T.mids β :=
    fun a => (mem_leftVars T a.1).mp a.2
  choose β hβ using hβ
  have hj : ∀ a : T.leftVars, ∃ j, j ∈ T.cols (β a) := fun a => T.cols_nonempty _
  choose j hj using hj
  have := core (α := T.leftVars) Finset.univ (fun a p => D.U p a.1)
    (fun p a' => D.C (a'.1.1, j a') p * D.V p (a'.1.2, j a')) D.h ?_
  · simpa using this
  intro a a'
  have ho : (a'.1.1, j a') ∈ T.outputs := (mem_outputs T _).mpr ⟨β a', (hβ a').1, hj a'⟩
  have hb : (a'.1.2, j a') ∈ T.rightVars := (mem_rightVars T _).mpr ⟨β a', (hβ a').2, hj a'⟩
  have key := hD.2 _ ho a.1 a.2 _ hb
  have hinc : T.Incident a.1 (a'.1.2, j a') (a'.1.1, j a') ↔ a = a' := by
    constructor
    · rintro ⟨γ, _, _, h3, _, h5⟩
      apply Subtype.ext
      apply Prod.ext
      · exact (congrArg Prod.fst h5).symm
      · exact h3.symm
    · rintro rfl
      exact ⟨β a, (hβ a).1, (hβ a).2, rfl, hj a, rfl⟩
  have e1 : ∑ p ∈ Finset.univ, D.U p a.1 * (D.C (a'.1.1, j a') p * D.V p (a'.1.2, j a')) =
      ∑ p, D.C (a'.1.1, j a') p * D.U p a.1 * D.V p (a'.1.2, j a') := by
    apply Finset.sum_congr rfl; intro p _; ring
  rw [e1, ← ite_iff hinc]
  exact key

theorem partY (T : BlockTensor I K J B) (D : IdentityData I K J P) (hD : D.Computes T) :
    T.rightVars.card ≤ Fintype.card P := by
  classical
  have hβ : ∀ b : T.rightVars, ∃ β, b.1.1 ∈ T.mids β ∧ b.1.2 ∈ T.cols β :=
    fun b => (mem_rightVars T b.1).mp b.2
  choose β hβ using hβ
  have hi : ∀ b : T.rightVars, ∃ i, i ∈ T.rows (β b) := fun b => T.rows_nonempty _
  choose i hi using hi
  have := core (α := T.rightVars) Finset.univ
    (fun b p => D.C (i b, b.1.2) p * D.U p (i b, b.1.1))
    (fun p b' => D.V p b'.1) D.h ?_
  · simpa using this
  intro b b'
  have ho : (i b, b.1.2) ∈ T.outputs := (mem_outputs T _).mpr ⟨β b, hi b, (hβ b).2⟩
  have ha : (i b, b.1.1) ∈ T.leftVars := (mem_leftVars T _).mpr ⟨β b, hi b, (hβ b).1⟩
  have key := hD.2 _ ho _ ha b'.1 b'.2
  have hinc : T.Incident (i b, b.1.1) b'.1 (i b, b.1.2) ↔ b = b' := by
    constructor
    · rintro ⟨γ, _, _, h3, _, h5⟩
      apply Subtype.ext
      apply Prod.ext
      · exact h3.symm
      · have := congrArg Prod.snd h5; simpa using this
    · rintro rfl
      exact ⟨β b, hi b, (hβ b).1, rfl, (hβ b).2, rfl⟩
  have e1 : ∑ p ∈ Finset.univ, D.C (i b, b.1.2) p * D.U p (i b, b.1.1) * D.V p b'.1 =
      ∑ p, D.C (i b, b.1.2) p * D.U p (i b, b.1.1) * D.V p b'.1 := rfl
  rw [e1, ← ite_iff hinc]
  exact key

theorem hall (T : BlockTensor I K J B) (D : IdentityData I K J P) (hD : D.Computes T)
    (s : Finset T.Out) : s.card ≤ (s.biUnion fun o => D.Prel o.1).card := by
  classical
  have hβ : ∀ o : T.Out, ∃ β, o.1.1 ∈ T.rows β ∧ o.1.2 ∈ T.cols β :=
    fun o => (mem_outputs T o.1).mp o.2
  choose β hβ using hβ
  have hk : ∀ o : T.Out, ∃ k, k ∈ T.mids (β o) := fun o => T.mids_nonempty _
  choose k hk using hk
  have := core (α := s) (s.biUnion fun o => D.Prel o.1)
    (fun o p => D.C o.1.1 p)
    (fun p o' => D.U p (o'.1.1.1, k o'.1) * D.V p (k o'.1, o'.1.1.2)) D.h ?_
  · simpa using this
  intro o o'
  have ha : (o'.1.1.1, k o'.1) ∈ T.leftVars :=
    (mem_leftVars T _).mpr ⟨β o'.1, (hβ o'.1).1, hk o'.1⟩
  have hb : (k o'.1, o'.1.1.2) ∈ T.rightVars :=
    (mem_rightVars T _).mpr ⟨β o'.1, hk o'.1, (hβ o'.1).2⟩
  have key := hD.2 o.1.1 o.1.2 _ ha _ hb
  have hinc : T.Incident (o'.1.1.1, k o'.1) (k o'.1, o'.1.1.2) o.1.1 ↔ o = o' := by
    constructor
    · rintro ⟨γ, _, _, _, _, h5⟩
      apply Subtype.ext; apply Subtype.ext
      exact h5
    · rintro rfl
      exact ⟨β o.1, (hβ o.1).1, hk o.1, rfl, (hβ o.1).2, rfl⟩
  have e1 : ∑ p ∈ s.biUnion (fun o => D.Prel o.1),
      D.C o.1.1 p * (D.U p (o'.1.1.1, k o'.1) * D.V p (k o'.1, o'.1.1.2)) =
      ∑ p, D.C o.1.1 p * D.U p (o'.1.1.1, k o'.1) * D.V p (k o'.1, o'.1.1.2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (s.biUnion fun o => D.Prel o.1))]
    · apply Finset.sum_congr rfl; intro p _; ring
    · intro p _ hp
      have hC : D.C o.1.1 p = 0 := by
        by_contra hne
        apply hp
        rw [Finset.mem_biUnion]
        exact ⟨o.1, o.2, by simp [IdentityData.Prel, hne]⟩
      rw [hC]; ring
  rw [e1, ← ite_iff hinc]
  exact key

theorem partLen (T : BlockTensor I K J B) (D : IdentityData I K J P) (hD : D.Computes T)
    (o : I × J) (ho : o ∈ T.outputs) : T.len o ≤ (D.Prel o).card := by
  classical
  obtain ⟨β, hr, hc⟩ := (mem_outputs T o).mp ho
  have hlen : T.len o = (T.mids β).card := by
    unfold BlockTensor.len
    rw [Finset.sum_eq_single β]
    · simp [BlockTensor.blockOutputs, Finset.mem_product, hr, hc]
    · intro γ _ hγ
      have : o ∉ T.blockOutputs γ := by
        intro hm
        simp only [BlockTensor.blockOutputs, Finset.mem_product] at hm
        exact Finset.disjoint_left.mp (T.rows_disjoint γ β hγ) hm.1 hr
      simp [this]
    · intro h; exact absurd (Finset.mem_univ β) h
  rw [hlen]
  have := core (α := T.mids β) (D.Prel o)
    (fun k p => D.C o p * D.U p (o.1, k.1))
    (fun p k' => D.V p (k'.1, o.2)) D.h ?_
  · simpa using this
  intro k k'
  have ha : (o.1, k.1) ∈ T.leftVars := (mem_leftVars T _).mpr ⟨β, hr, k.2⟩
  have hb : (k'.1, o.2) ∈ T.rightVars := (mem_rightVars T _).mpr ⟨β, k'.2, hc⟩
  have key := hD.2 o ho _ ha _ hb
  have hinc : T.Incident (o.1, k.1) (k'.1, o.2) o ↔ k = k' := by
    constructor
    · rintro ⟨γ, _, _, h3, _, _⟩
      exact Subtype.ext h3.symm
    · rintro rfl
      exact ⟨β, hr, k.2, rfl, hc, rfl⟩
  have e1 : ∑ p ∈ D.Prel o, D.C o p * D.U p (o.1, k.1) * D.V p (k'.1, o.2) =
      ∑ p, D.C o p * D.U p (o.1, k.1) * D.V p (k'.1, o.2) := by
    rw [← Finset.sum_subset (Finset.subset_univ (D.Prel o))]
    intro p _ hp
    have hC : D.C o p = 0 := by
      by_contra hne
      exact hp (by simp [IdentityData.Prel, hne])
    rw [hC]; ring
  rw [e1, ← ite_iff hinc]
  exact key

end MMA2

open MatMulDS in
theorem solution {I K J B P : Type} [Fintype I] [Fintype K] [Fintype J] [Fintype B] [Fintype P]
    [DecidableEq I] [DecidableEq K] [DecidableEq J] [DecidableEq B] [DecidableEq P]
    (T : BlockTensor I K J B) (D : IdentityData I K J P) (hD : D.Computes T) :
    T.leftVars.card ≤ Fintype.card P ∧ T.rightVars.card ≤ Fintype.card P ∧
    T.outputs.card ≤ Fintype.card P ∧
    (∀ o ∈ T.outputs, T.len o ≤ (D.Prel o).card) ∧
    ∃ ρ : T.Out → P, D.IsPrivateMap T ρ := by
  classical
  refine ⟨MMA2.partX T D hD, MMA2.partY T D hD, ?_, MMA2.partLen T D hD, ?_⟩
  · have h := MMA2.hall T D hD Finset.univ
    have h2 := Finset.card_le_univ (Finset.univ.biUnion fun o : T.Out => D.Prel o.1)
    simp only [Finset.card_univ, Fintype.card_coe] at h
    exact h.trans h2
  · obtain ⟨f, hf1, hf2⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun o : T.Out => D.Prel o.1)).mp
        (MMA2.hall T D hD)
    exact ⟨f, hf1, hf2⟩
