-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:03.3938+00:00
-- url     : https://prove2.me/submissions/62dc7082-c8e4-43bf-8f3e-ddb7dd7d9404

import Mathlib
import Definitions.hex_28.hex_e7.Def_ExtremalForrelation_Nonadaptive_Instance
import Theorems.hex_e8.hex_52.Thm_ExtremalForrelation_Nonadaptive_lemma_3
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical
namespace ExtremalForrelation.Nonadaptive.Lemma6Aux
open ExtremalForrelation.Nonadaptive

lemma minBin_mem {n : ℕ} (s : Finset (V n)) (hs : s.Nonempty) : minBin s ∈ s := by
  unfold minBin; rw [dif_pos hs]; exact (s.exists_min_image binVal hs).choose_spec.1

lemma rep_mk {n : ℕ} (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    Submodule.Quotient.mk (rep W c) = c := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W c
  have h := minBin_mem (Finset.univ.filter (fun y : V n => (Submodule.Quotient.mk y : V n ⧸ W) =
    Submodule.Quotient.mk x)) ⟨x, by simp⟩
  unfold rep
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  convert h

lemma dot_add_left {n : ℕ} (a b c : V n) : dot (a + b) c = dot a c + dot b c := by
  simp [dot, add_mul, Finset.sum_add_distrib]

lemma dot_add_right {n : ℕ} (a b c : V n) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, mul_add, Finset.sum_add_distrib]

lemma dot_comm {n : ℕ} (a b : V n) : dot a b = dot b a := by
  unfold dot; exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

lemma dot_zero_left {n : ℕ} (a : V n) : dot 0 a = 0 := by simp [dot]

lemma sub_eq_add' {n : ℕ} (a b : V n) : a - b = a + b := by
  funext k; simp only [Pi.sub_apply, Pi.add_apply]
  generalize a k = x; generalize b k = y
  fin_cases x <;> fin_cases y <;> rfl

lemma add_self' {n : ℕ} (a : V n) : a + a = 0 := by
  funext k; simp only [Pi.add_apply, Pi.zero_apply]
  generalize a k = x; fin_cases x <;> rfl

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

lemma neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  rcases Nat.even_or_odd (a.val + b.val) with h | h
  · rw [h.neg_one_pow, (Nat.even_iff.mp h ▸ (by norm_num : Even 0) : Even ((a.val + b.val) % 2)).neg_one_pow]
  · rw [h.neg_one_pow, (Nat.odd_iff.mp h ▸ (by norm_num : Odd 1) : Odd ((a.val + b.val) % 2)).neg_one_pow]

lemma neg_one_pow_sq (a : ZMod 2) : (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ a.val = 1 := by
  rw [← neg_one_pow_add, zmod2_add_self]; simp

lemma mk_eq_iff_add_mem {n : ℕ} (W : Submodule (ZMod 2) (V n)) (x y : V n) :
    (Submodule.Quotient.mk x : V n ⧸ W) = Submodule.Quotient.mk y ↔ x + y ∈ W := by
  rw [Submodule.Quotient.eq, sub_eq_add']

lemma two_rpow_neg_half {n : ℕ} (hn : 2 ∣ n) :
    (2 : ℝ) ^ (-(n : ℝ) / 2) = ((2 : ℝ) ^ (n / 2))⁻¹ := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (2 * k) / 2 = k by omega, show (-((2 * k : ℕ) : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
lemma uavg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    uavg α f ≤ uavg α g := by
  unfold uavg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

lemma uavg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uavg α f := by
  unfold uavg; exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (by positivity)

lemma uavg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg α (fun a => f a + g a) = uavg α f + uavg α g := by
  unfold uavg; rw [Finset.sum_add_distrib, add_div]

lemma uavg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg α (fun a => f a - g a) = uavg α f - uavg α g := by
  unfold uavg; rw [Finset.sum_sub_distrib, sub_div]

lemma uavg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uavg α (fun a => c * f a) = c * uavg α f := by
  unfold uavg; rw [← Finset.mul_sum, mul_div_assoc]

lemma uavg_one_le {α : Type*} [Fintype α] : uavg α (fun _ => (1 : ℝ)) ≤ 1 := by
  unfold uavg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_self (by positivity)]

lemma uavg_one_of_nonempty {α : Type*} [Fintype α] [Nonempty α] :
    uavg α (fun _ => (1 : ℝ)) = 1 := by
  unfold uavg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_self (by have := Fintype.card_pos (α := α); positivity)]

/-- The probabilities of the values of a function under the uniform law sum to 1. -/
lemma sum_uprob_eq_one {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (F : α → β) :
    ∑ b, uprob (fun a => F a = b) = 1 := by
  unfold uprob uavg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [div_self (by have := Fintype.card_pos (α := α); positivity)]

lemma uprob_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ uprob P := by
  unfold uprob; exact uavg_nonneg (fun a => by split_ifs <;> norm_num)

/-- Swap a finite sum with a uniform average. -/
lemma sum_uavg {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ∑ b, uavg α (fun a => f a b) = uavg α (fun a => ∑ b, f a b) := by
  unfold uavg; rw [← Finset.sum_div, Finset.sum_comm]

lemma tv_nonneg {α : Type*} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tv μ ν := by
  unfold tv; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun a _ => abs_nonneg _))

lemma tv_triangle {α : Type*} [Fintype α] (μ ν ρ : α → ℝ) : tv μ ν ≤ tv μ ρ + tv ν ρ := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro a _
  calc |μ a - ν a| = |(μ a - ρ a) - (ν a - ρ a)| := by ring_nf
    _ ≤ |μ a - ρ a| + |ν a - ρ a| := abs_sub _ _

lemma tv_le_one {α : Type*} [Fintype α] (μ ν : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ1 : ∑ a, μ a ≤ 1) (hν1 : ∑ a, ν a ≤ 1) : tv μ ν ≤ 1 := by
  unfold tv
  have : ∑ a, |μ a - ν a| ≤ ∑ a, (μ a + ν a) := by
    apply Finset.sum_le_sum; intro a _
    rw [abs_le]; constructor <;> linarith [hμ a, hν a]
  rw [Finset.sum_add_distrib] at this
  linarith

lemma extract {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E] (s : Set E) (k : ℕ)
    (hk : k ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s)) :
    ∃ v : Fin k → E, LinearIndependent (ZMod 2) v ∧ ∀ i, v i ∈ s := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent (ZMod 2) s
  have hbfin : b.Finite := Set.toFinite b
  set bf := hbfin.toFinset with hbf
  have hli' : LinearIndepOn (ZMod 2) id (bf : Set E) := by
    rw [hbf, Set.Finite.coe_toFinset]; exact hli
  have hcard : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (bf : Set E)) = bf.card :=
    finrank_span_finset_eq_card hli'
  have hspan' : Submodule.span (ZMod 2) (bf : Set E) = Submodule.span (ZMod 2) s := by
    rw [hbf, Set.Finite.coe_toFinset, hspan]
  rw [hspan'] at hcard
  obtain ⟨T, hTb, hTc⟩ := Finset.exists_subset_card_eq (s := bf) (n := k) (by omega)
  have hliT : LinearIndepOn (ZMod 2) id (T : Set E) := hli'.mono (by exact_mod_cast hTb)
  refine ⟨fun i => (T.equivFin.symm (Fin.cast hTc.symm i)).1, ?_, ?_⟩
  · have h2 : LinearIndependent (ZMod 2) (fun x : T => (x : E)) := hliT
    exact h2.comp _ ((T.equivFin.symm.injective).comp (Fin.cast_injective _))
  · intro i
    have h := (T.equivFin.symm (Fin.cast hTc.symm i)).2
    have : (T.equivFin.symm (Fin.cast hTc.symm i)).1 ∈ bf := hTb h
    rw [hbf, Set.Finite.mem_toFinset] at this
    exact hbs this

/-- The differences `x + x'` of points of `S`. -/
def diffsOf {n : ℕ} (S : Finset (V n)) : Set (V n) := {z | ∃ x ∈ S, ∃ x' ∈ S, z = x + x'}

lemma bad_S {n : ℕ} (A : Finset (V n)) (r : ℕ)
    (hdim : r < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffsOf A))) :
    ∃ S ⊆ A, S.card = r + 2 ∧
      r + 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffsOf S)) := by
  have hne : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have : diffsOf (∅ : Finset (V n)) = ∅ := by
      ext z; simp [diffsOf]
    rw [this, Submodule.span_empty, finrank_bot] at hdim
    omega
  obtain ⟨x0, hx0⟩ := hne
  set s' : Set (V n) := (fun x => x0 + x) '' (A : Set (V n)) with hs'
  have hspan : Submodule.span (ZMod 2) s' = Submodule.span (ZMod 2) (diffsOf A) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨x, hx, rfl⟩; exact ⟨x0, hx0, x, hx, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, x', hx', rfl⟩
      have e : x + x' = (x0 + x) + (x0 + x') := by
        rw [add_add_add_comm, add_self', zero_add]
      rw [e]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
        (Submodule.subset_span ⟨x', hx', rfl⟩)
  obtain ⟨v, hv, hvs⟩ := extract s' (r + 1) (by rw [hspan]; omega)
  have hvA : ∀ i, x0 + v i ∈ A := by
    intro i
    obtain ⟨x, hx, hxe⟩ := hvs i
    rw [← hxe, ← add_assoc, add_self', zero_add]; exact hx
  refine ⟨insert x0 (Finset.univ.image (fun i => x0 + v i)), ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨i, _, rfl⟩
    · exact hx0
    · exact hvA i
  · have hinj : Function.Injective (fun i => x0 + v i) :=
      fun i j h => hv.injective (add_left_cancel h)
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hinj]
    · simp
    · rw [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      have : v i = 0 := by
        have h3 : x0 + (x0 + v i) = x0 + x0 := by rw [hi]
        rwa [← add_assoc, add_self', zero_add] at h3
      exact hv.ne_zero i this
  · have hsub : Set.range v ⊆ diffsOf (insert x0 (Finset.univ.image (fun i => x0 + v i))) := by
      rintro _ ⟨i, rfl⟩
      refine ⟨x0, Finset.mem_insert_self _ _, x0 + v i, ?_, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · rw [← add_assoc, add_self', zero_add]
    have := Submodule.finrank_mono (Submodule.span_mono (R := ZMod 2) hsub)
    rw [finrank_span_eq_card hv] at this
    simpa using this

lemma uprob_mono {α : Type*} [Fintype α] {P P' : α → Prop} (h : ∀ a, P a → P' a) :
    uprob P ≤ uprob P' := by
  unfold uprob
  apply uavg_mono; intro a
  by_cases hp : P a
  · rw [if_pos hp, if_pos (h a hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

lemma event_le {n : ℕ} (hn : 4 ∣ n) (S : Finset (V n)) (r : ℕ) (hrm : r < n / 2)
    (hS : r + 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffsOf S))) :
    uprob (fun K : Grass n => ∀ z ∈ diffsOf S, z ∈ K.1) ≤ (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) := by
  obtain ⟨v, hv, hvs⟩ := extract (diffsOf S) (r + 1) hS
  calc uprob (fun K : Grass n => ∀ z ∈ diffsOf S, z ∈ K.1)
      ≤ uprob (fun K : Grass n => ∀ ℓ, v ℓ ∈ K.1) :=
        uprob_mono (fun K hK ℓ => hK _ (hvs ℓ))
    _ ≤ _ := (lemma_3 hn).2.1 (r + 1) (by omega) v hv

lemma uprob_orth {n : ℕ} (hn : 2 ∣ n) (P : Submodule (ZMod 2) (V n) → Prop) :
    uprob (fun K : Grass n => P (orth K.1)) = uprob (fun K : Grass n => P K.1) := by
  have hdim : ∀ K : Grass n, Module.finrank (ZMod 2) (orth K.1) = n / 2 := by
    intro K; rw [(orth_basics K.1).1, K.2]; omega
  let e : Grass n ≃ Grass n :=
    { toFun := fun K => ⟨orth K.1, hdim K⟩
      invFun := fun K => ⟨orth K.1, hdim K⟩
      left_inv := fun K => Subtype.ext ((orth_basics K.1).2.1)
      right_inv := fun K => Subtype.ext ((orth_basics K.1).2.1) }
  unfold uprob uavg
  congr 1
  exact Fintype.sum_equiv e _ _ (fun K => rfl)

lemma grass_nonempty {n : ℕ} : Nonempty (Grass n) := by
  let b : Fin (n / 2) → V n := fun i => Pi.single (Fin.castLE (Nat.div_le_self n 2) i) 1
  have hb : LinearIndependent (ZMod 2) b := by
    have := (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent
    have hinj : Function.Injective (Fin.castLE (Nat.div_le_self n 2)) := Fin.castLE_injective _
    have h2 := this.comp _ hinj
    convert h2 using 1
    funext i; simp [b]
  exact ⟨⟨Submodule.span (ZMod 2) (Set.range b), by
    rw [finrank_span_eq_card hb]; simp⟩⟩

lemma diffSet_eq {n : ℕ} (Q : Finset (V n)) (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W) :
    diffSet Q W c = diffsOf (Q.filter (fun x => (Submodule.Quotient.mk x : V n ⧸ W) = c)) := by
  ext z
  simp only [diffSet, diffsOf, Set.mem_setOf_eq, Finset.mem_filter]
  constructor
  · rintro ⟨x, hx, x', hx', h1, h2, rfl⟩; exact ⟨x, ⟨hx, h1⟩, x', ⟨hx', h2⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h1⟩, x', ⟨hx', h2⟩, rfl⟩; exact ⟨x, hx, x', hx', h1, h2, rfl⟩

/-- A bad coset of `W` yields an `(r+2)`-subset of `Q` with `(r+1)`-dimensional differences,
all lying in `W`. -/
lemma bad_coset {n : ℕ} (Q : Finset (V n)) (r : ℕ) (W : Submodule (ZMod 2) (V n)) (c : V n ⧸ W)
    (hc : r < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffSet Q W c))) :
    ∃ S ∈ Q.powersetCard (r + 2),
      r + 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffsOf S)) ∧
      ∀ z ∈ diffsOf S, z ∈ W := by
  rw [diffSet_eq] at hc
  obtain ⟨S, hSA, hcard, hdim⟩ := bad_S _ r hc
  refine ⟨S, Finset.mem_powersetCard.2 ⟨hSA.trans (Finset.filter_subset _ _), hcard⟩, hdim, ?_⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  have h1 := (Finset.mem_filter.1 (hSA hx)).2
  have h2 := (Finset.mem_filter.1 (hSA hx')).2
  rw [← mk_eq_iff_add_mem, h1, h2]

end ExtremalForrelation.Nonadaptive.Lemma6Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma6Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (r : ℕ) (hr1 : 1 ≤ r) (hrm : r < n / 2) :
    1 - 2 * (Nat.choose Q.card (r + 2) : ℝ) * (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) ≤
      uprob (fun K : Grass n => IsGood Q r K.1) := by
  have := grass_nonempty (n := n)
  have h2 : 2 ∣ n := dvd_trans (by norm_num) hn
  set ε : ℝ := (((2 : ℝ) ^ (n / 2))⁻¹) ^ (r + 1) with hε
  have hεnn : 0 ≤ ε := by positivity
  set PS := Q.powersetCard (r + 2) with hPS
  set cond : Finset (V n) → Prop := fun S =>
    r + 1 ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (diffsOf S)) with hcond
  set E : Finset (V n) → Submodule (ZMod 2) (V n) → Prop := fun S W => ∀ z ∈ diffsOf S, z ∈ W
    with hE
  -- pointwise union bound
  have hpt : ∀ K : Grass n, (if IsGood Q r K.1 then (0 : ℝ) else 1) ≤
      ∑ S ∈ PS, (if cond S then ((if E S K.1 then (1 : ℝ) else 0) +
        (if E S (orth K.1) then 1 else 0)) else 0) := by
    intro K
    have hnn : ∀ S ∈ PS, (0 : ℝ) ≤ (if cond S then ((if E S K.1 then (1 : ℝ) else 0) +
        (if E S (orth K.1) then 1 else 0)) else 0) := by
      intro S _; split_ifs <;> norm_num
    by_cases hg : IsGood Q r K.1
    · rw [if_pos hg]; exact Finset.sum_nonneg hnn
    · rw [if_neg hg]
      have hbad : ∃ S ∈ PS, cond S ∧ (E S K.1 ∨ E S (orth K.1)) := by
        unfold IsGood at hg
        rw [not_and_or] at hg
        rcases hg with hg | hg
        · push Not at hg
          obtain ⟨c, hc⟩ := hg
          obtain ⟨S, hS, hd, hz⟩ := bad_coset Q r K.1 c hc
          exact ⟨S, hS, hd, Or.inl hz⟩
        · push Not at hg
          obtain ⟨d, hd⟩ := hg
          obtain ⟨S, hS, hdd, hz⟩ := bad_coset Q r (orth K.1) d hd
          exact ⟨S, hS, hdd, Or.inr hz⟩
      obtain ⟨S, hS, hc, hE'⟩ := hbad
      refine le_trans ?_ (Finset.single_le_sum hnn hS)
      rw [if_pos hc]
      rcases hE' with h | h
      · rw [if_pos h]; split_ifs <;> norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
  -- average
  have hbad_le : uavg (Grass n) (fun K => if IsGood Q r K.1 then (0 : ℝ) else 1) ≤
      2 * (Nat.choose Q.card (r + 2) : ℝ) * ε := by
    refine (uavg_mono hpt).trans ?_
    have hswap : uavg (Grass n) (fun K => ∑ S ∈ PS, (if cond S then
        ((if E S K.1 then (1 : ℝ) else 0) + (if E S (orth K.1) then 1 else 0)) else 0)) =
        ∑ S ∈ PS, uavg (Grass n) (fun K => if cond S then
        ((if E S K.1 then (1 : ℝ) else 0) + (if E S (orth K.1) then 1 else 0)) else 0) := by
      unfold uavg; rw [Finset.sum_comm, Finset.sum_div]
    rw [hswap]
    have hterm : ∀ S ∈ PS, uavg (Grass n) (fun K => if cond S then
        ((if E S K.1 then (1 : ℝ) else 0) + (if E S (orth K.1) then 1 else 0)) else 0) ≤ 2 * ε := by
      intro S _
      by_cases hc : cond S
      · simp only [if_pos hc]
        rw [uavg_add]
        have e1 : uavg (Grass n) (fun K => if E S K.1 then (1 : ℝ) else 0) =
            uprob (fun K : Grass n => E S K.1) := by
          unfold uprob uavg; congr; funext K; dsimp only; congr
        have e2 : uavg (Grass n) (fun K => if E S (orth K.1) then (1 : ℝ) else 0) =
            uprob (fun K : Grass n => E S (orth K.1)) := by
          unfold uprob uavg; congr; funext K; dsimp only; congr
        rw [e1, e2, uprob_orth h2 (E S)]
        have := event_le hn S r hrm hc
        linarith
      · simp only [if_neg hc]
        unfold uavg; simp; positivity
    calc ∑ S ∈ PS, uavg (Grass n) (fun K => if cond S then
          ((if E S K.1 then (1 : ℝ) else 0) + (if E S (orth K.1) then 1 else 0)) else 0)
        ≤ ∑ S ∈ PS, 2 * ε := Finset.sum_le_sum hterm
      _ = 2 * (Nat.choose Q.card (r + 2) : ℝ) * ε := by
          rw [Finset.sum_const, hPS, Finset.card_powersetCard, nsmul_eq_mul]; ring
  have hsplit : uprob (fun K : Grass n => IsGood Q r K.1) +
      uavg (Grass n) (fun K => if IsGood Q r K.1 then (0 : ℝ) else 1) = 1 := by
    unfold uprob
    rw [← uavg_add]
    have : (fun K : Grass n => (if IsGood Q r K.1 then (1 : ℝ) else 0) +
        (if IsGood Q r K.1 then (0 : ℝ) else 1)) = fun _ => 1 := by
      funext K; split_ifs <;> norm_num
    rw [this, uavg_one_of_nonempty]
  linarith
