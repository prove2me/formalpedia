-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:02:59.563539+00:00
-- url     : https://prove2.me/submissions/64f299a2-9791-4c8f-b80e-dbbdb41577d8

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical
namespace ExtremalForrelation.Nonadaptive.Lemma3Aux
open ExtremalForrelation.Nonadaptive

/-! ### Linear automorphisms act transitively on linearly independent tuples -/

lemma sumExtend_inl {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (i : ι) : Module.Basis.sumExtend hs (Sum.inl i) = v i := by
  simp [Module.Basis.sumExtend]
  rfl

lemma exists_equiv_comp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {t : ℕ} (v w : Fin t → V) (hv : LinearIndependent K v)
    (hw : LinearIndependent K w) : ∃ g : V ≃ₗ[K] V, ∀ i, g (v i) = w i := by
  let bv := Module.Basis.sumExtend hv
  let bw := Module.Basis.sumExtend hw
  have := Module.Finite.finite_basis bv
  have := Module.Finite.finite_basis bw
  have : Finite (Module.Basis.sumExtendIndex hv) :=
    Finite.of_injective (β := Fin t ⊕ _) _ Sum.inr_injective
  have : Finite (Module.Basis.sumExtendIndex hw) :=
    Finite.of_injective (β := Fin t ⊕ _) _ Sum.inr_injective
  have h1 := (Module.finrank_eq_nat_card_basis bv).symm.trans
    (Module.finrank_eq_nat_card_basis bw)
  rw [Nat.card_sum, Nat.card_sum] at h1
  have h2 : Nat.card (Module.Basis.sumExtendIndex hv) =
      Nat.card (Module.Basis.sumExtendIndex hw) := by omega
  obtain ⟨e⟩ := Finite.card_eq.mp h2
  refine ⟨bv.equiv bw (Equiv.sumCongr (Equiv.refl _) e), fun i => ?_⟩
  have := bv.equiv_apply (Sum.inl i) bw (Equiv.sumCongr (Equiv.refl _) e)
  simp only [bv, bw, sumExtend_inl, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply] at this
  exact this

/-! ### Counting linearly independent tuples -/

/-- Ordered linearly independent `t`-tuples with all entries in `W`. -/
noncomputable def LI {n : ℕ} (W : Submodule (ZMod 2) (V n)) (t : ℕ) : Finset (Fin t → V n) :=
  Finset.univ.filter (fun v => LinearIndependent (ZMod 2) v ∧ ∀ i, v i ∈ W)

/-- `T d t = ∏_{r<t} (2^d - 2^r)`. -/
def T (d t : ℕ) : ℕ := ∏ i : Fin t, (2 ^ d - 2 ^ i.val)

lemma card_LI {n : ℕ} (W : Submodule (ZMod 2) (V n)) (t : ℕ)
    (ht : t ≤ Module.finrank (ZMod 2) W) :
    (LI W t).card = T (Module.finrank (ZMod 2) W) t := by
  have h := card_linearIndependent (K := ZMod 2) (V := W) ht
  rw [ZMod.card] at h
  rw [T, ← h, LI, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun v => ⟨fun i => ⟨v.1 i, v.2.2 i⟩,
        LinearIndependent.of_comp W.subtype (by exact v.2.1)⟩
      invFun := fun s => ⟨fun i => (s.1 i : V n),
        s.2.map' W.subtype (Submodule.ker_subtype W), fun i => (s.1 i).2⟩
      left_inv := fun v => rfl
      right_inv := fun s => rfl }

/-- Number of `K ∈ Grass n` containing all entries of `v`. -/
noncomputable def Ncount {n t : ℕ} (v : Fin t → V n) : ℕ :=
  (Finset.univ.filter (fun K : Grass n => ∀ i, v i ∈ K.1)).card

lemma double_count {n : ℕ} (t : ℕ) :
    ∑ K : Grass n, (LI K.1 t).card =
      ∑ v ∈ LI (⊤ : Submodule (ZMod 2) (V n)) t, Ncount (n := n) v := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (Finset.univ : Finset (Grass n)))
    (t := LI (⊤ : Submodule (ZMod 2) (V n)) t) (r := fun K v => ∀ i, v i ∈ K.1)
  refine (Finset.sum_congr rfl (fun K _ => ?_)).trans this
  simp only [Finset.bipartiteAbove, LI, Finset.filter_filter]
  congr 1
  ext v
  simp

lemma N_le {n t : ℕ} (v w : Fin t → V n) (hv : LinearIndependent (ZMod 2) v)
    (hw : LinearIndependent (ZMod 2) w) : Ncount (n := n) v ≤ Ncount (n := n) w := by
  obtain ⟨g, hg⟩ := exists_equiv_comp v w hv hw
  unfold Ncount
  let f : Grass n → Grass n := fun K =>
    ⟨K.1.map (g : V n →ₗ[ZMod 2] V n), by rw [LinearEquiv.finrank_map_eq]; exact K.2⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro K hK
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hK ⊢
    intro i
    rw [← hg i]
    exact Submodule.mem_map_of_mem (hK i)
  · intro K1 _ K2 _ h
    apply Subtype.ext
    exact Submodule.map_injective_of_injective g.injective (congrArg Subtype.val h)

lemma card_filter_eq_one {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (a : α)
    (h : ∀ b, P b ↔ b = a) : (Finset.univ.filter P).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨a, by ext b; simp [h]⟩

lemma N_eq_one {n : ℕ} (v : Fin (n / 2) → V n) (hv : LinearIndependent (ZMod 2) v) :
    Ncount (n := n) v = 1 := by
  have hs : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = n / 2 := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  refine card_filter_eq_one _ (⟨Submodule.span (ZMod 2) (Set.range v), hs⟩ : Grass n) ?_
  intro K
  constructor
  · intro hK
    apply Subtype.ext
    have hle : Submodule.span (ZMod 2) (Set.range v) ≤ K.1 :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hK)
    exact (Submodule.eq_of_le_of_finrank_eq hle (hs.trans K.2.symm)).symm
  · rintro rfl i
    exact Submodule.subset_span (Set.mem_range_self i)

lemma finrank_top' (n : ℕ) :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (V n)) = n := by
  rw [finrank_top, Module.finrank_fin_fun]

/-! ### Arithmetic -/

lemma uprob_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uprob P = ((Finset.univ.filter P).card : ℝ) / Fintype.card α := by
  unfold uprob uavg
  rw [Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : P a <;> simp [h]

lemma uprob_unique {α : Type*} [Fintype α] (P : α → Prop) (a : α) (h : ∀ b, P b ↔ b = a) :
    uprob P = 1 / Fintype.card α := by
  rw [uprob_eq, card_filter_eq_one P a h, Nat.cast_one]

lemma uprob_le {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (M : ℝ) (hM : 0 < M)
    (h : ((Finset.univ.filter P).card : ℝ) * M ≤ Fintype.card α) : uprob P ≤ M⁻¹ := by
  rw [uprob_eq]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | h0
  · rw [h0]; simp [hM.le]
  · have h0' : (0 : ℝ) < Fintype.card α := by exact_mod_cast h0
    rw [div_le_iff₀ h0', inv_mul_eq_div, le_div_iff₀ hM]
    exact h

lemma T_pos {d t : ℕ} (h : t ≤ d) : 0 < T d t := by
  unfold T
  refine Finset.prod_pos (fun i _ => ?_)
  have : 2 ^ i.val < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

lemma T_mul_le {m n : ℕ} (h : m ≤ n) (t : ℕ) : T m t * (2 ^ (n - m)) ^ t ≤ T n t := by
  unfold T
  have : (2 ^ (n - m)) ^ t = ∏ _i : Fin t, 2 ^ (n - m) := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' (fun i _ => ?_)
  rw [Nat.sub_mul, ← pow_add, Nat.add_sub_cancel' h]
  exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right _ (by positivity)) _

lemma T_le_pow (d t : ℕ) : T d t ≤ (2 ^ d) ^ t := by
  unfold T
  have : (2 ^ d) ^ t = ∏ _i : Fin t, 2 ^ d := by simp
  rw [this]
  exact Finset.prod_le_prod' (fun i _ => Nat.sub_le _ _)

lemma f_bound (m : ℕ) :
    1 / 4 + (1 / 2 : ℝ) ^ (m + 2) ≤ ∏ i ∈ Finset.range (m + 1), (1 - (1 / 2 : ℝ) ^ (i + 1)) := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.prod_range_succ]
    set F := ∏ i ∈ Finset.range (k + 1), (1 - (1 / 2 : ℝ) ^ (i + 1))
    set x := (1 / 2 : ℝ) ^ (k + 2) with hx
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 4 := by
      rw [hx, pow_succ, pow_succ]
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have e1 : (1 / 2 : ℝ) ^ (k + 1 + 2) = x / 2 := by rw [hx]; ring
    have := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 - x)
    nlinarith

lemma f_gt (m : ℕ) : 1 / 4 < ∏ i ∈ Finset.range m, (1 - (1 / 2 : ℝ) ^ (i + 1)) := by
  rcases m with _ | k
  · norm_num
  · have := f_bound k
    have : (0 : ℝ) < (1 / 2) ^ (k + 2) := by positivity
    linarith

lemma real_bound (m : ℕ) :
    (2 : ℝ) ^ (m * m) < 4 * ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i) := by
  have h1 : ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m - 2 ^ i) =
      ∏ i ∈ Finset.range m, ((2 : ℝ) ^ m * (1 - (1 / 2 : ℝ) ^ (i + 1))) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have : (2 : ℝ) ^ m = 2 ^ (m - 1 - i) * 2 ^ (i + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [this, mul_sub, mul_one, mul_assoc, ← mul_pow]
    norm_num
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
  have := f_gt m
  have : (0 : ℝ) < 2 ^ (m * m) := by positivity
  nlinarith

end ExtremalForrelation.Nonadaptive.Lemma3Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma3Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) :
    Nat.card (Grass n) < 2 ^ (n ^ 2 / 4 + 2) ∧
    (∀ t : ℕ, t ≤ n / 2 → ∀ v : Fin t → V n, LinearIndependent (ZMod 2) v →
      uprob (fun K : Grass n => ∀ ℓ, v ℓ ∈ K.1) ≤ (((2 : ℝ) ^ (n / 2))⁻¹) ^ t) ∧
    (∀ K₀ : Grass n,
      uprob (fun K : Grass n => orth K.1 = K₀.1) = 1 / (Nat.card (Grass n) : ℝ)) := by
  obtain ⟨k, rfl⟩ := hn
  have hm : 4 * k / 2 = 2 * k := by omega
  have hsub : 4 * k - 4 * k / 2 = 4 * k / 2 := by omega
  -- sum of `|LI K t|` over the Grassmannian
  have hsumK : ∀ t, t ≤ 4 * k / 2 →
      ∑ K : Grass (4 * k), (LI K.1 t).card = Fintype.card (Grass (4 * k)) * T (4 * k / 2) t := by
    intro t ht
    rw [Finset.sum_congr rfl (fun K _ => by rw [card_LI K.1 t (by rw [K.2]; exact ht), K.2]),
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hLItop : ∀ t, t ≤ 4 * k → (LI (⊤ : Submodule (ZMod 2) (V (4 * k)))  t).card = T (4 * k) t := by
    intro t ht
    rw [card_LI _ t (by rw [finrank_top']; exact ht), finrank_top']
  refine ⟨?_, ?_, ?_⟩
  · -- (1)
    have key : Fintype.card (Grass (4 * k)) * T (4 * k / 2) (4 * k / 2) = T (4 * k) (4 * k / 2) := by
      rw [← hsumK _ le_rfl, double_count, Finset.sum_congr rfl (fun v hv => N_eq_one v
        (by simp only [LI, Finset.mem_filter] at hv; exact hv.2.1)), Finset.sum_const, smul_eq_mul,
        mul_one, hLItop _ (by omega)]
    rw [Nat.card_eq_fintype_card]
    rw [hm] at key
    have hT := T_le_pow (4 * k) (2 * k)
    have hreal : (T (2 * k) (2 * k) : ℝ) = ∏ i ∈ Finset.range (2 * k), ((2 : ℝ) ^ (2 * k) - 2 ^ i) := by
      rw [T, Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => (((2 ^ (2 * k) - 2 ^ i : ℕ)) : ℝ))]
      refine Finset.prod_congr rfl (fun i hi => ?_)
      rw [Finset.mem_range] at hi
      have : 2 ^ i ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) hi.le
      push_cast [this]
      ring
    have hb := real_bound (2 * k)
    rw [← hreal] at hb
    have hexp : (4 * k) ^ 2 / 4 = 2 * k * (2 * k) := by
      have : (4 * k) ^ 2 = 4 * (2 * k * (2 * k)) := by ring
      rw [this]; omega
    rw [hexp]
    have hpos : (0 : ℝ) < T (2 * k) (2 * k) := by exact_mod_cast T_pos le_rfl
    have hkey : (Fintype.card (Grass (4 * k)) : ℝ) * T (2 * k) (2 * k) = T (4 * k) (2 * k) := by
      exact_mod_cast key
    have hT' : (T (4 * k) (2 * k) : ℝ) ≤ (2 : ℝ) ^ (2 * k * (2 * k)) * 2 ^ (2 * k * (2 * k)) := by
      have : ((2 ^ (4 * k)) ^ (2 * k) : ℕ) = 2 ^ (2 * k * (2 * k)) * 2 ^ (2 * k * (2 * k)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
      exact_mod_cast hT.trans this.le
    have : (Fintype.card (Grass (4 * k)) : ℝ) < 2 ^ (2 * k * (2 * k) + 2) := by
      rw [pow_add]
      by_contra hc
      push Not at hc
      have h4 : (0 : ℝ) < 2 ^ (2 * k * (2 * k)) := by positivity
      nlinarith
    exact_mod_cast this
  · -- (2)
    intro t ht v hv
    have hN : T (4 * k) t * Ncount (n := 4 * k) v ≤
        Fintype.card (Grass (4 * k)) * T (4 * k / 2) t := by
      rw [← hsumK t ht, double_count, ← hLItop t (by omega), ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun w hw => N_le v w hv
        (by simp only [LI, Finset.mem_filter] at hw; exact hw.2.1))
    have hT := T_mul_le (show 4 * k / 2 ≤ 4 * k by omega) t
    rw [hsub] at hT
    have hTp : 0 < T (4 * k) t := T_pos (by omega)
    have hfin : Ncount (n := 4 * k) v * (2 ^ (4 * k / 2)) ^ t ≤ Fintype.card (Grass (4 * k)) := by
      refine Nat.le_of_mul_le_mul_left ?_ hTp
      calc T (4 * k) t * (Ncount (n := 4 * k) v * (2 ^ (4 * k / 2)) ^ t)
          = (T (4 * k) t * Ncount (n := 4 * k) v) * (2 ^ (4 * k / 2)) ^ t := by ring
        _ ≤ (Fintype.card (Grass (4 * k)) * T (4 * k / 2) t) * (2 ^ (4 * k / 2)) ^ t :=
            Nat.mul_le_mul_right _ hN
        _ = Fintype.card (Grass (4 * k)) * (T (4 * k / 2) t * (2 ^ (4 * k / 2)) ^ t) := by ring
        _ ≤ Fintype.card (Grass (4 * k)) * T (4 * k) t := Nat.mul_le_mul_left _ hT
        _ = T (4 * k) t * Fintype.card (Grass (4 * k)) := by ring
    have hfinR : (Ncount (n := 4 * k) v : ℝ) * ((2 : ℝ) ^ (4 * k / 2)) ^ t ≤
        Fintype.card (Grass (4 * k)) := by exact_mod_cast hfin
    rw [inv_pow]
    exact uprob_le (fun K : Grass (4 * k) => ∀ ℓ, v ℓ ∈ K.1) (((2 : ℝ) ^ (4 * k / 2)) ^ t)
      (by positivity) hfinR
  · -- (3)
    intro K₀
    have hfr : Module.finrank (ZMod 2) (orth K₀.1) = 4 * k / 2 := by
      rw [(orth_basics K₀.1).1, K₀.2, hsub]
    rw [Nat.card_eq_fintype_card]
    refine uprob_unique _ (⟨orth K₀.1, hfr⟩ : Grass (4 * k)) ?_
    intro K
    constructor
    · intro h
      apply Subtype.ext
      change K.1 = orth K₀.1
      rw [← h, (orth_basics K.1).2.1]
    · rintro rfl
      exact (orth_basics K₀.1).2.1
