-- Prove2me | solution 1 for CoverModular.Supplement.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @ywei
-- created : 2026-12-02T14:16:45.570651+00:00
-- url     : https://prove2.me/submissions/80323f88-4cac-4409-a193-21de36d976fa

import Definitions.hex_d8.hex_35.Def_CoverModular_Supplement_h
import Definitions.hex_a1.hex_8e.Def_CoverModular_Supplement_IsOptimalAux
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Definitions.hex_7b.hex_9c.Def_CoverModular_Supplement_IsOptimalPrimal
import Definitions.hex_f1.hex_eb.Def_CoverModular_Supplement_alphaBar

namespace CoverModular.Supplement.LemmaFourProof

variable {U : Type*} [DecidableEq U] {m n : ℕ}
variable {a : Fin m → Fin n → ℕ} {p : Fin n → ℝ} {b : Fin m → ℝ} {J : U → Finset (Fin n)}

theorem mem_jUnion {S : Finset U} {j : Fin n} :
    j ∈ jUnion J S ↔ ∃ k ∈ S, j ∈ J k := Finset.mem_biUnion

theorem objective_le_h {S : Finset U} {x : Fin n → ℝ}
    (hbound : BddAbove (objective p '' {y | Feasible a b J S y})) (hx : Feasible a b J S x) :
    objective p x ≤ h a p b J S := le_csSup hbound ⟨x, hx, rfl⟩

theorem feasible_mono {S T : Finset U} {x : Fin n → ℝ} (hST : S ⊆ T)
    (hx : Feasible a b J S x) : Feasible a b J T x :=
  ⟨hx.1, fun j hj => hx.2.1 j fun h => by
    obtain ⟨k, hk, hjk⟩ := mem_jUnion.mp h
    exact hj (mem_jUnion.mpr ⟨k, hST hk, hjk⟩), hx.2.2⟩

noncomputable def load (a : Fin m → Fin n → ℕ) (x : Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j, (a i j : ℝ) * x j

private theorem load_nonneg (a : Fin m → Fin n → ℕ) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (i : Fin m) :
    0 ≤ load a x i := Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx j)

private noncomputable def fraction (a : Fin m → Fin n → ℕ) (b : Fin m → ℝ)
    (v : Fin n → ℝ) (i : Fin m) : ℝ := load a v i / b i

private noncomputable def columnCharge (a : Fin m → Fin n → ℕ) (b : Fin m → ℝ)
    (v : Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, (a i j : ℝ) * fraction a b v i

noncomputable def charge (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ)
    (u v : Fin n → ℝ) : ℝ := ∑ j, (p j * u j) * columnCharge a b v j

private theorem fraction_bounds (hb : ∀ i, 0 ≤ b i) {S : Finset U} {v : Fin n → ℝ}
    (hv : Feasible a b J S v) (i : Fin m) : 0 ≤ fraction a b v i ∧ fraction a b v i ≤ 1 := by
  refine ⟨div_nonneg (load_nonneg a hv.2.2 i) (hb i), ?_⟩
  by_cases hi : b i = 0
  · simp [fraction, hi]
  · exact (div_le_iff₀ (lt_of_le_of_ne (hb i) (Ne.symm hi))).2 (by simpa [load] using hv.1 i)

private theorem fraction_mul {S : Finset U} {v : Fin n → ℝ}
    (hv : Feasible a b J S v) (i : Fin m) : fraction a b v i * b i = load a v i := by
  by_cases hi : b i = 0
  · have hle : load a v i ≤ b i := hv.1 i
    have hz : load a v i = 0 := le_antisymm (hle.trans_eq hi) (load_nonneg a hv.2.2 i)
    simp [hi, hz]
  · exact div_mul_cancel₀ _ hi

/-- Keep as much of the incumbent as the new allocation permits on every row. -/
theorem augmentation_le (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 ≤ b i)
    {S : Finset U} {k : U} {u v : Fin n → ℝ} (hu : Feasible a b J S u)
    (hv : Feasible a b J {k} v)
    (hbdd : BddAbove (objective p '' {x | Feasible a b J (insert k S) x})) :
    objective p v + objective p u - charge a p b u v ≤ h a p b J (insert k S) := by
  let keep := fun j => max 0 (1 - columnCharge a b v j)
  let y := fun j => v j + keep j * u j
  have hr (i : Fin m) (j : Fin n) (hij : a i j ≠ 0) : fraction a b v i ≤ columnCharge a b v j := by
    have hA : (1 : ℝ) ≤ a i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hij
    have hnon := (fraction_bounds hb hv i).1
    calc
      fraction a b v i ≤ (a i j : ℝ) * fraction a b v i := by
        simpa using mul_le_mul_of_nonneg_right hA hnon
      _ ≤ _ := Finset.single_le_sum (f := fun r => (a r j : ℝ) * fraction a b v r)
        (fun r _ => mul_nonneg (Nat.cast_nonneg _) (fraction_bounds hb hv r).1) (Finset.mem_univ i)
  have hy : Feasible a b J (insert k S) y := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      let q := fraction a b v i
      have hq : q ≤ 1 := (fraction_bounds hb hv i).2
      have hterm (j : Fin n) : (a i j : ℝ) * (keep j * u j) ≤ (1 - q) * ((a i j : ℝ) * u j) := by
        by_cases hij : a i j = 0
        · simp [hij]
        · have hkeep : keep j ≤ 1 - q := max_le (sub_nonneg.mpr hq) (sub_le_sub_left (hr i j hij) _)
          calc
            _ = keep j * ((a i j : ℝ) * u j) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hkeep (mul_nonneg (Nat.cast_nonneg _) (hu.2.2 j))
      have hu_i : load a u i ≤ b i := hu.1 i
      change load a y i ≤ b i
      calc
        load a y i = load a v i + ∑ j, (a i j : ℝ) * (keep j * u j) := by
          simp [load, y, mul_add, Finset.sum_add_distrib]
        _ ≤ load a v i + (1 - q) * load a u i := by
          unfold load
          rw [Finset.mul_sum]
          exact add_le_add_right (Finset.sum_le_sum fun j _ => hterm j) _
        _ ≤ load a v i + (1 - q) * b i :=
          add_le_add_right (mul_le_mul_of_nonneg_left hu_i (sub_nonneg.mpr hq)) _
        _ = b i := by
          have he : q * b i = load a v i := fraction_mul hv i
          linarith only [he]
    · intro j hj
      have hu' := feasible_mono (Finset.subset_insert k S) hu
      have hv' := feasible_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k S)) hv
      simp [y, hu'.2.1 j hj, hv'.2.1 j hj]
    · intro j
      exact add_nonneg (hv.2.2 j) (mul_nonneg (le_max_left _ _) (hu.2.2 j))
  calc
    objective p v + objective p u - charge a p b u v =
        ∑ j, (p j * v j + (1 - columnCharge a b v j) * (p j * u j)) := by
      unfold objective charge
      simp only [mul_comm (1 - _) (p _ * _), mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    _ ≤ objective p y := by
      apply Finset.sum_le_sum
      intro j _
      have hi := mul_le_mul_of_nonneg_right (le_max_right 0 (1 - columnCharge a b v j))
        (mul_nonneg (hp j) (hu.2.2 j))
      change _ ≤ p j * (v j + keep j * u j)
      change _ ≤ keep j * (p j * u j) at hi
      linarith only [hi]
    _ ≤ h a p b J (insert k S) := objective_le_h hbdd hy

end CoverModular.Supplement.LemmaFourProof

namespace CoverModular.Supplement.LemmaFourProof

open Matrix

theorem auxiliary_primal {U : Type*} [DecidableEq U] {m n : ℕ}
    (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ) (b : Fin m → ℝ) (J : U → Finset (Fin n))
    (αbar α : Fin m → ℝ) (k : U) (hb : ∀ i, 0 ≤ b i)
    (hα : IsOptimalAux a p b J αbar k α) :
    ∃ v, Feasible a b J {k} v ∧
      objective (fun j => p j - ∑ i, (a i j : ℝ) * αbar i) v = ∑ i, b i * α i := by
  let q := fun j => p j - ∑ i, (a i j : ℝ) * αbar i
  let M : Matrix (Fin n ⊕ Fin m) (Fin m) ℝ := Matrix.of (Sum.elim
    (fun j i => if j ∈ J k then -(a i j : ℝ) else 0) (fun r i => if r = i then -1 else 0))
  let d : Fin n ⊕ Fin m → ℝ := Sum.elim (fun j => if j ∈ J k then -q j else 0) (fun _ => 0)
  let c : Fin m → ℝ := fun i => -b i
  have hsys (w : Fin m → ℝ) : M *ᵥ w ≤ d ↔ IsFeasibleAux a p J αbar k w := by
    have hl (j : Fin n) (hj : j ∈ J k) : (M *ᵥ w) (Sum.inl j) = -(∑ i, (a i j : ℝ) * w i) := by
      simp [M, mulVec, dotProduct, hj, neg_mul, Finset.sum_neg_distrib]
    have hr (i : Fin m) : (M *ᵥ w) (Sum.inr i) = -w i := by
      simp [M, mulVec, dotProduct, ite_mul]
    constructor
    · intro hw
      refine ⟨fun i => ?_, fun j hj => ?_⟩
      · have hi := hw (Sum.inr i)
        rw [hr] at hi
        exact neg_nonpos.mp hi
      · have h := hw (Sum.inl j)
        rw [hl j hj] at h
        have hh : -(∑ i, (a i j : ℝ) * w i) ≤ -q j := by simpa [d, hj] using h
        exact neg_le_neg_iff.mp hh
    · intro hw s
      cases s with
      | inl j =>
        by_cases hj : j ∈ J k
        · rw [hl j hj]
          change -(∑ i, (a i j : ℝ) * w i) ≤ (if j ∈ J k then -q j else 0)
          rw [if_pos hj]
          exact neg_le_neg (hw.2 j hj)
        · simp [M, d, mulVec, dotProduct, hj]
      | inr i =>
        rw [hr]
        exact neg_nonpos.mpr (hw.1 i)
  let part (y : Fin n ⊕ Fin m → ℝ) (j : Fin n) := if j ∈ J k then y (Sum.inl j) else 0
  have hcoef (y : Fin n ⊕ Fin m → ℝ) (i : Fin m) :
      (Mᵀ *ᵥ y) i = -(load a (part y) i) - y (Sum.inr i) := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, transpose_apply, M, of_apply, Sum.elim_inl, Sum.elim_inr]
    have he : (∑ j : Fin n, (if j ∈ J k then -(a i j : ℝ) else 0) * y (Sum.inl j)) =
        -(load a (part y) i) := by
      rw [load, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => by by_cases hj : j ∈ J k <;> simp [part, hj])
    rw [he]
    simp [ite_mul, Finset.sum_ite_eq', sub_eq_add_neg]
  let y₀ : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ => 0) b
  have hy₀ : 0 ≤ y₀ ∧ Mᵀ *ᵥ y₀ = c := by
    refine ⟨fun s => by cases s <;> simp [y₀, hb], ?_⟩
    funext i
    rw [hcoef]
    simp [y₀, part, load, c]
  obtain ⟨w, y, hw, hy, hMy, heq, hopt⟩ := LP.strong_duality_matrix M d c
    ⟨α, (hsys α).mpr hα.1⟩ ⟨y₀, hy₀⟩
  change ∀ s, 0 ≤ y s at hy
  have hdot (z : Fin m → ℝ) : c ⬝ᵥ z = -(∑ i, b i * z i) := by
    simp [dotProduct, c, Finset.sum_neg_distrib]
  have heq_opt : c ⬝ᵥ w = c ⬝ᵥ α := by
    refine le_antisymm ?_ (hopt α ((hsys α).mpr hα.1))
    rw [hdot, hdot, neg_le_neg_iff]
    exact hα.2 w ((hsys w).mp hw)
  have hobj : d ⬝ᵥ y = -objective q (part y) := by
    simp only [dotProduct, Fintype.sum_sum_type, d, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [objective, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ => by by_cases hj : j ∈ J k <;> simp [part, hj])
  refine ⟨part y, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    have hi := congrFun hMy i
    rw [hcoef] at hi
    change -load a (part y) i - y (Sum.inr i) = -b i at hi
    change load a (part y) i ≤ b i
    linarith only [hi, hy (Sum.inr i)]
  · intro j hj
    have hn : j ∉ J k := fun he => hj (mem_jUnion.mpr ⟨k, Finset.mem_singleton_self _, he⟩)
    simp [part, hn]
  · intro j
    by_cases hj : j ∈ J k
    · simpa only [part, if_pos hj] using hy (Sum.inl j)
    · simp [part, hj]
  · rw [heq_opt, hdot, hobj] at heq
    exact neg_inj.mp heq.symm

end CoverModular.Supplement.LemmaFourProof

namespace CoverModular.Supplement.LemmaFourProof

variable {U : Type*} [DecidableEq U] {m n : ℕ}
variable {a : Fin m → Fin n → ℕ} {p : Fin n → ℝ} {b : Fin m → ℝ} {J : U → Finset (Fin n)}

private theorem zero_column_profit {S : Finset U} {u : Fin n → ℝ}
    (hu : IsOptimalPrimal a p b J S u) {j : Fin n} (hj : j ∈ jUnion J S)
    (hz : ∀ i, a i j = 0) : p j ≤ 0 := by
  let w (l : Fin n) := u l + if l = j then 1 else 0
  have hw : Feasible a b J S w := by
    refine ⟨fun i => ?_, fun l hl => ?_, fun l => ?_⟩
    · have h : load a w i = load a u i := by
        unfold load
        apply Finset.sum_congr rfl
        intro l _
        by_cases he : l = j
        · subst l
          simp [hz i]
        · simp [w, he]
      change load a w i ≤ b i
      rw [h]
      exact hu.1.1 i
    · have hne : l ≠ j := fun h => hl (h ▸ hj)
      simp [w, hne, hu.1.2.1 l hl]
    · exact add_nonneg (hu.1.2.2 l) (by split <;> norm_num)
  have ho : objective p w = objective p u + p j := by
    simp [w, objective, mul_add, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq']
  linarith only [hu.2 w hw, ho]

private theorem insert_bounded (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 ≤ b i)
    {S : Finset U} {k : U} {u : Fin n → ℝ} {α : Fin m → ℝ}
    (hu : IsOptimalPrimal a p b J S u)
    (hα : IsFeasibleAux a p J (alphaBar a p b u) k α) :
    BddAbove (objective p '' {x | Feasible a b J (insert k S) x}) := by
  let R := ∑ i, b i
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hb i
  refine ⟨∑ j, p j * R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  apply Finset.sum_le_sum
  intro j _
  by_cases hpj : p j = 0
  · simp [hpj]
  · apply mul_le_mul_of_nonneg_left _ (hp j)
    by_cases hj : j ∈ jUnion J (insert k S)
    · have hn : ∃ i, a i j ≠ 0 := by
        by_contra! hz
        have hp0 : p j ≤ 0 := by
          obtain ⟨l, hl, hjl⟩ := mem_jUnion.mp hj
          rcases Finset.mem_insert.mp hl with rfl | hlS
          · simpa [hz] using hα.2 j hjl
          · exact zero_column_profit hu (mem_jUnion.mpr ⟨l, hlS, hjl⟩) hz
        exact hpj (le_antisymm hp0 (hp j))
      obtain ⟨i, hi⟩ := hn
      have hai : (1 : ℝ) ≤ a i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
      calc
        x j ≤ (a i j : ℝ) * x j := by simpa using mul_le_mul_of_nonneg_right hai (hx.2.2 j)
        _ ≤ load a x i := Finset.single_le_sum (f := fun j => (a i j : ℝ) * x j)
          (fun l _ => mul_nonneg (Nat.cast_nonneg _) (hx.2.2 l)) (Finset.mem_univ j)
        _ ≤ b i := hx.1 i
        _ ≤ R := Finset.single_le_sum (fun l _ => hb l) (Finset.mem_univ i)
    · simpa [hx.2.1 j hj] using hR

private theorem charge_eq (u v : Fin n → ℝ) :
    charge a p b u v = ∑ j, (∑ i, (a i j : ℝ) * alphaBar a p b u i) * v j := by
  unfold charge columnCharge
  calc
    _ = ∑ i, (∑ j, p j * (a i j : ℝ) * u j) * fraction a b v i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ i, alphaBar a p b u i * load a v i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [alphaBar, fraction, div_eq_mul_inv]
      ring
    _ = _ := by
      simp_rw [load, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end CoverModular.Supplement.LemmaFourProof

open CoverModular.Supplement CoverModular.Supplement.LemmaFourProof

set_option linter.unusedVariables false in
theorem solution {U : Type*} [DecidableEq U] {m n : ℕ} (a : Fin m → Fin n → ℕ) (p : Fin n → ℝ)
    (b : Fin m → ℝ) (J : U → Finset (Fin n)) (hp : ∀ j, 0 ≤ p j) (hb : ∀ i, 0 < b i)
    (S T : Finset U) (k : U) (hk : k ∈ S ∪ T) (xS : Fin n → ℝ)
    (hxS : IsOptimalPrimal a p b J S xS) (αk : Fin m → ℝ)
    (hαk : IsOptimalAux a p b J (alphaBar a p b xS) k αk) :
    ∑ i, b i * αk i + h a p b J S ≤ h a p b J (insert k S) := by
  have hb₀ (i : Fin m) : 0 ≤ b i := (hb i).le
  have hvS : h a p b J S = objective p xS := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨xS, hxS.1, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hxS.2 x hx⟩
  obtain ⟨v, hv, hval⟩ := auxiliary_primal a p b J (alphaBar a p b xS) αk k hb₀ hαk
  have hchange : objective p v - charge a p b xS v = ∑ i, b i * αk i := by
    rw [charge_eq]
    unfold objective at hval ⊢
    simpa only [sub_mul, Finset.sum_sub_distrib] using hval
  have hm := augmentation_le hp hb₀ hxS.1 hv (insert_bounded hp hb₀ hxS hαk.1)
  rw [hvS]
  linarith only [hm, hchange]
