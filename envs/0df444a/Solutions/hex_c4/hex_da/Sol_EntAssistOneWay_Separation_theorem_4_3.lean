-- Prove2me | solution 1 for EntAssistOneWay.Separation.theorem_4_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:41:01.377008+00:00
-- url     : https://prove2.me/submissions/70475a5f-4b25-4049-83ef-ad7a72887c14

import Definitions.hex_2d.hex_f2.Def_EntAssistOneWay_Separation_GroupProblems
import Definitions.hex_fb.hex_f0.Def_EntAssistOneWay_Separation_SMPProtocol

open scoped BigOperators ComplexOrder
open Classical
open BooleanHiddenPartition.LowerBounds
set_option autoImplicit false

open EntAssistOneWay.Separation
noncomputable section

namespace T43

/-- Number of functions with a prescribed collision. -/
lemma collision_sum {G : Type} [Fintype G] (N : ℕ) (h g : G) (hne : g ≠ h) :
    (∑ f : G → Fin N, (if f h = f g then (1:ℝ) else 0)) =
      ∑ _φ : ({j // j ≠ h} → Fin N), (1:ℝ) := by
  rw [← (Equiv.piSplitAt h (fun _ => Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.piSplitAt_symm_apply, dif_pos rfl, dif_neg hne]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  simp

lemma total_sum {G : Type} [Fintype G] (N : ℕ) (h : G) :
    (∑ _f : G → Fin N, (1:ℝ)) = N * ∑ _φ : ({j // j ≠ h} → Fin N), (1:ℝ) := by
  rw [← (Equiv.piSplitAt h (fun _ => Fin N)).symm.sum_comp, Fintype.sum_prod_type]
  simp

/-- Collision probability bound for a uniformly random function. -/
lemma collision_bound {G : Type} [Fintype G] (N : ℕ) (hN : 0 < N) (S : Finset G) (g : G)
    (hg : g ∉ S) :
    (∑ f : G → Fin N, (if ∃ h ∈ S, f h = f g then (1:ℝ) else 0)) * N ≤
      S.card * ∑ _f : G → Fin N, (1:ℝ) := by
  have h1 : ∀ f : G → Fin N, (if ∃ h ∈ S, f h = f g then (1:ℝ) else 0) ≤
      ∑ h ∈ S, (if f h = f g then (1:ℝ) else 0) := by
    intro f
    split_ifs with hex
    · obtain ⟨h, hh, hfh⟩ := hex
      calc (1:ℝ) = if f h = f g then (1:ℝ) else 0 := by rw [if_pos hfh]
        _ ≤ ∑ h ∈ S, (if f h = f g then (1:ℝ) else 0) :=
          Finset.single_le_sum (f := fun h => if f h = f g then (1:ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hh
    · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have h2 : (∑ f : G → Fin N, (if ∃ h ∈ S, f h = f g then (1:ℝ) else 0)) ≤
      ∑ h ∈ S, ∑ f : G → Fin N, (if f h = f g then (1:ℝ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun f _ => h1 f)
  have h3 : ∀ h ∈ S, (∑ f : G → Fin N, (if f h = f g then (1:ℝ) else 0)) * N =
      ∑ _f : G → Fin N, (1:ℝ) := by
    intro h hh
    have hne : g ≠ h := fun e => hg (e ▸ hh)
    rw [collision_sum N h g hne, total_sum N h, mul_comm]
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  calc (∑ f : G → Fin N, (if ∃ h ∈ S, f h = f g then (1:ℝ) else 0)) * N
      ≤ (∑ h ∈ S, ∑ f : G → Fin N, (if f h = f g then (1:ℝ) else 0)) * N :=
        mul_le_mul_of_nonneg_right h2 hNpos.le
    _ = ∑ h ∈ S, (∑ f : G → Fin N, (if f h = f g then (1:ℝ) else 0)) * N := Finset.sum_mul _ _ _
    _ = ∑ _h ∈ S, ∑ _f : G → Fin N, (1:ℝ) := Finset.sum_congr rfl h3
    _ = S.card * ∑ _f : G → Fin N, (1:ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]


/-- The Finset of a subgroup. -/
noncomputable def sset {G : Type} [Group G] [Fintype G] {k : ℕ} (H : SmallSubgroup G k) :
    Finset G := ((H.val : Subgroup G) : Set G).toFinset

lemma mem_sset {G : Type} [Group G] [Fintype G] {k : ℕ} (H : SmallSubgroup G k) (x : G) :
    x ∈ sset H ↔ x ∈ H.val := by
  simp [sset]

lemma card_sset {G : Type} [Group G] [Fintype G] {k : ℕ} (H : SmallSubgroup G k) :
    (sset H).card ≤ k := by
  have h := H.property
  rw [sset, Set.toFinset_card]
  rw [← Nat.card_eq_fintype_card]
  exact h

/-- The acceptance sum: probability of a collision with the subgroup under a random hash. -/
lemma accept_bounds {G : Type} [Group G] [Fintype G] {k : ℕ} (N : ℕ) (hN : 3 * k ≤ N) (hk : 1 ≤ k)
    (H : SmallSubgroup G k) (g : G) :
    ((g ∈ H.val) → 1 ≤ ((Fintype.card (G → Fin N) : ℝ))⁻¹ *
        ∑ f : G → Fin N, (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0)) ∧
    ((g ∉ H.val) → ((Fintype.card (G → Fin N) : ℝ))⁻¹ *
        ∑ f : G → Fin N, (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0) ≤ 1 / 3) := by
  have hNpos : 0 < N := by omega
  have hcard : (0:ℝ) < (Fintype.card (G → Fin N) : ℝ) := by
    have : 0 < Fintype.card (G → Fin N) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hNpos⟩⟩
    exact_mod_cast this
  have htot : (∑ _f : G → Fin N, (1:ℝ)) = (Fintype.card (G → Fin N) : ℝ) := by simp
  constructor
  · intro hg
    have hall : ∀ f : G → Fin N, (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0) = 1 := by
      intro f
      rw [if_pos ⟨g, (mem_sset H g).mpr hg, rfl⟩]
    rw [Finset.sum_congr rfl (fun f _ => hall f), htot, inv_mul_cancel₀ hcard.ne']
  · intro hg
    have hb := collision_bound N hNpos (sset H) g (fun h => hg ((mem_sset H g).mp h))
    rw [htot] at hb
    have hS : ((sset H).card : ℝ) ≤ k := by exact_mod_cast card_sset H
    have hNk : (3 * k : ℝ) ≤ N := by exact_mod_cast hN
    have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
    rw [inv_mul_le_iff₀ hcard]
    -- sum ≤ card * |S| / N ≤ card / 3
    have : (∑ f : G → Fin N, (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0)) ≤
        ((sset H).card : ℝ) * (Fintype.card (G → Fin N) : ℝ) / N := by
      rw [le_div_iff₀ hNr]; exact hb
    calc (∑ f : G → Fin N, (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0))
        ≤ ((sset H).card : ℝ) * (Fintype.card (G → Fin N) : ℝ) / N := this
      _ ≤ (Fintype.card (G → Fin N) : ℝ) * (1 / 3) := by
          rw [div_le_iff₀ hNr]
          have hk0 : (0:ℝ) ≤ k := by positivity
          nlinarith [hcard.le]

/-- The decoder of the first protocol. -/
noncomputable def dec1 {G : Type} [Group G] [Fintype G] (k c : ℕ) (f : G → Fin (2 ^ c)) :
    SmallSubgroup G k → Fin (2 ^ c) → Bool :=
  fun H m => decide (∃ h ∈ sset H, f h = m)

noncomputable def proto1 (G : Type) [Group G] [Fintype G] (k c : ℕ) :
    ClassicalProtocol G (SmallSubgroup G k) c where
  weight s := ∑ f : G → Fin (2 ^ c),
    if s = (f, dec1 k c f) then ((Fintype.card (G → Fin (2 ^ c)) : ℝ))⁻¹ else 0
  nonneg s := Finset.sum_nonneg (fun f _ => by split_ifs <;> positivity)
  total := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have : 0 < Fintype.card (G → Fin (2 ^ c)) :=
      Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by positivity⟩⟩
    field_simp

lemma accept1 (G : Type) [Group G] [Fintype G] (k c : ℕ) (g : G) (H : SmallSubgroup G k) :
    classicalAccept (proto1 G k c) g H = ((Fintype.card (G → Fin (2 ^ c)) : ℝ))⁻¹ *
      ∑ f : G → Fin (2 ^ c), (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0) := by
  unfold classicalAccept proto1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_eq_single (f, dec1 k c f)]
  · simp [dec1]
  · intro s _ hs; rw [if_neg hs, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h


lemma three_k_le_pow (k : ℕ) (hk : 1 ≤ k) : 3 * k ≤ 2 ^ logCeil (3 * k) := by
  have h3k : (0:ℝ) < (3 * k : ℕ) := by positivity
  have h1 : Real.logb 2 ((3 * k : ℕ) : ℝ) ≤ (logCeil (3 * k) : ℝ) := by
    unfold logCeil log₂; exact Nat.le_ceil _
  have h2 : ((3 * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (logCeil (3 * k) : ℝ) := by
    calc ((3 * k : ℕ) : ℝ) = (2:ℝ) ^ (Real.logb 2 ((3 * k : ℕ) : ℝ)) :=
          (Real.rpow_logb (by norm_num) (by norm_num) h3k).symm
      _ ≤ (2 : ℝ) ^ (logCeil (3 * k) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_natCast] at h2
  exact_mod_cast h2

/-- Alice's encoding in the SMP protocol: the indicator of the hashed subgroup. -/
noncomputable def encA {G : Type} [Group G] [Fintype G] (k : ℕ) (f : G → Fin (3 * k)) :
    SmallSubgroup G k → Fin (2 ^ (3 * k)) :=
  fun H => finFunctionFinEquiv (fun i : Fin (3 * k) => if ∃ h ∈ sset H, f h = i then 1 else 0)

noncomputable def encB {G : Type} [Group G] [Fintype G] (k : ℕ) (hk : 1 ≤ k)
    (f : G → Fin (3 * k)) : G → Fin (2 ^ logCeil (3 * k)) :=
  fun g => ⟨(f g).val, lt_of_lt_of_le (f g).isLt (three_k_le_pow k hk)⟩

noncomputable def referee2 (k : ℕ) : Fin (2 ^ (3 * k)) → Fin (2 ^ logCeil (3 * k)) → Bool :=
  fun a b => if hb : b.val < 3 * k then decide (finFunctionFinEquiv.symm a ⟨b.val, hb⟩ = 1) else false

noncomputable def proto2 (G : Type) [Group G] [Fintype G] (k : ℕ) (hk : 1 ≤ k) :
    SMPProtocol (SmallSubgroup G k) G (3 * k) (logCeil (3 * k)) where
  law :=
    { mass := fun t => ∑ f : G → Fin (3 * k),
        if t = (encA k f, encB k hk f) then ((Fintype.card (G → Fin (3 * k)) : ℝ))⁻¹ else 0
      nonneg := fun t => Finset.sum_nonneg (fun f _ => by split_ifs <;> positivity)
      total := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have : 0 < Fintype.card (G → Fin (3 * k)) :=
          Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩
        field_simp }
  referee := referee2 k

lemma referee2_enc {G : Type} [Group G] [Fintype G] (k : ℕ) (hk : 1 ≤ k) (f : G → Fin (3 * k))
    (H : SmallSubgroup G k) (g : G) :
    referee2 k (encA k f H) (encB k hk f g) = decide (∃ h ∈ sset H, f h = f g) := by
  unfold referee2 encA encB
  simp only [Fin.isLt, dif_pos, Equiv.symm_apply_apply]
  by_cases hex : ∃ h ∈ sset H, f h = f g
  · have : (⟨(f g).val, (f g).isLt⟩ : Fin (3 * k)) = f g := Fin.eta _ _
    simp only [this, hex, if_true, decide_true]
  · have : (⟨(f g).val, (f g).isLt⟩ : Fin (3 * k)) = f g := Fin.eta _ _
    simp only [this, hex, if_false, decide_false]
    decide

lemma accept2 (G : Type) [Group G] [Fintype G] (k : ℕ) (hk : 1 ≤ k) (H : SmallSubgroup G k)
    (g : G) :
    smpAccept (proto2 G k hk) H g = ((Fintype.card (G → Fin (3 * k)) : ℝ))⁻¹ *
      ∑ f : G → Fin (3 * k), (if ∃ h ∈ sset H, f h = f g then (1:ℝ) else 0) := by
  unfold smpAccept proto2
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_eq_single (encA k f, encB k hk f)]
  · simp only [if_true]
    have hr := referee2_enc k hk f H g
    simp only [hr, decide_eq_true_eq]
  · intro s _ hs; rw [if_neg hs, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h


lemma cost_a (k : ℕ) (hk : 2 ≤ k) : (logCeil (3 * k) : ℝ) ≤ 10 * log₂ k := by
  unfold logCeil log₂
  have hk0 : (0:ℝ) < k := by positivity
  have h3 : (0:ℝ) ≤ Real.logb 2 ((3 * k : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by norm_cast; omega)
  have hc := Nat.ceil_lt_add_one h3
  have hmul : Real.logb 2 ((3 * k : ℕ) : ℝ) = Real.logb 2 3 + Real.logb 2 k := by
    push_cast; exact Real.logb_mul (by norm_num) hk0.ne'
  have hl3 : Real.logb 2 3 ≤ 2 := by
    have h4 : Real.logb 2 (4:ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    calc Real.logb 2 3 ≤ Real.logb 2 4 :=
          (Real.logb_le_logb (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
      _ = 2 := h4
  have hlk : 1 ≤ Real.logb 2 k := by
    rw [← Real.logb_self_eq_one (show (1:ℝ) < 2 by norm_num)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) hk0).mpr (by exact_mod_cast hk)
  linarith

lemma cost_b (k : ℕ) (hk : 1 ≤ k) : ((3 * k + logCeil (3 * k) : ℕ) : ℝ) ≤ 10 * k := by
  have hle : logCeil (3 * k) ≤ 3 * k := by
    unfold logCeil log₂
    apply Nat.ceil_le.mpr
    have h1 : ((3 * k : ℕ) : ℝ) ≤ (2:ℝ) ^ (3 * k) := by exact_mod_cast (Nat.lt_two_pow_self).le
    have hpos : (0:ℝ) < ((3 * k : ℕ) : ℝ) := by positivity
    calc Real.logb 2 ((3 * k : ℕ) : ℝ) ≤ Real.logb 2 ((2:ℝ) ^ (3 * k)) :=
          (Real.logb_le_logb (by norm_num) hpos (by positivity)).mpr h1
      _ = ((3 * k : ℕ) : ℝ) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  have : 3 * k + logCeil (3 * k) ≤ 10 * k := by omega
  exact_mod_cast this

end T43

/-- Theorem 4.3, pp. 20, 24: the first protocol is Bob-to-Alice. -/
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [Group G] [Fintype G]
      (k : ℕ), 1 ≤ k → k ≤ Fintype.card G →
      (∃ P : ClassicalProtocol G (SmallSubgroup G k) (logCeil (3 * k)),
        ComputesWithError (fun g H => membership G k H g) (classicalAccept P) (1 / 3) ∧
        (2 ≤ k → (logCeil (3 * k) : ℝ) ≤ c * log₂ k)) ∧
      (∃ P : SMPProtocol (SmallSubgroup G k) G (3 * k) (logCeil (3 * k)),
        ComputesWithError (membership G k) (smpAccept P) (1 / 3) ∧
        ((3 * k + logCeil (3 * k) : ℕ) : ℝ) ≤ c * k) := by
  refine ⟨10, by norm_num, ?_⟩
  intro G _ _ k hk _
  refine ⟨⟨T43.proto1 G k (logCeil (3 * k)), ?_, T43.cost_a k⟩,
    ⟨T43.proto2 G k hk, ?_, T43.cost_b k hk⟩⟩
  · intro g H
    rw [T43.accept1]
    obtain ⟨h1, h2⟩ := T43.accept_bounds (2 ^ logCeil (3 * k)) (T43.three_k_le_pow k hk) hk H g
    constructor
    · intro hm
      have hg : g ∈ H.val := by simpa [membership] using hm
      have := h1 hg
      linarith
    · intro hm
      have hg : g ∉ H.val := by simpa [membership] using hm
      exact h2 hg
  · intro H g
    rw [T43.accept2]
    obtain ⟨h1, h2⟩ := T43.accept_bounds (3 * k) le_rfl hk H g
    constructor
    · intro hm
      have hg : g ∈ H.val := by simpa [membership] using hm
      have := h1 hg
      linarith
    · intro hm
      have hg : g ∉ H.val := by simpa [membership] using hm
      exact h2 hg

end
