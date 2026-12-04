-- Prove2me | solution 1 for StengelZeroSum.skew_symmetric_value_zero
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:12:02.193284+00:00
-- url     : https://prove2.me/submissions/95581a53-b9b1-49a8-b8a5-bd6cbaf47e24

import Mathlib
import Definitions.hex_d8.hex_2a.Def_ZeroSumLP_DantzigExt_MatrixGame

open Matrix ZeroSumLP.DantzigExt

/-- Farkas' lemma for finitely many generators, by induction on their number. -/
theorem tucker_farkas_fin {ρ : Type*} [Fintype ρ] :
    ∀ (n : ℕ) (f : Fin n → ρ → ℝ) (b : ρ → ℝ),
      (∃ c : Fin n → ℝ, 0 ≤ c ∧ b = ∑ j, c j • f j) ∨
        ∃ y : ρ → ℝ, (∀ j, 0 ≤ f j ⬝ᵥ y) ∧ b ⬝ᵥ y < 0 := by
  intro n
  induction n with
  | zero =>
    intro f b
    by_cases hb : b = 0
    · left; exact ⟨0, le_rfl, by simp [hb]⟩
    · right
      refine ⟨-b, fun j => j.elim0, ?_⟩
      have : 0 < b ⬝ᵥ b := by
        rcases Function.ne_iff.mp hb with ⟨r, hr⟩
        unfold dotProduct
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg (b i))
          ⟨r, Finset.mem_univ _, mul_self_pos.mpr hr⟩
      simpa [dotProduct_neg] using this
  | succ n ih =>
    intro f b
    set a := f 0
    set g : Fin n → ρ → ℝ := fun j => f j.succ
    rcases ih g b with ⟨c, hc, hb⟩ | ⟨y, hy, hby⟩
    · left
      refine ⟨Fin.cons 0 c, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · simpa using hc j
      · rw [Fin.sum_univ_succ]; simp [hb, g]
    by_cases hay : 0 ≤ a ⬝ᵥ y
    · right
      refine ⟨y, fun j => Fin.cases hay (fun j => hy j) j, hby⟩
    rw [not_le] at hay
    have hay0 : a ⬝ᵥ y ≠ 0 := hay.ne
    set proj : (ρ → ℝ) → ρ → ℝ := fun v => v - ((v ⬝ᵥ y) / (a ⬝ᵥ y)) • a with hproj
    rcases ih (fun j => proj (g j)) (proj b) with ⟨c, hc, hb'⟩ | ⟨y', hy', hby'⟩
    · left
      set T := ∑ j, c j * (g j ⬝ᵥ y)
      have hT : 0 ≤ T := Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (hy j))
      refine ⟨Fin.cons ((b ⬝ᵥ y - T) / (a ⬝ᵥ y)) c, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.cons_zero, Pi.zero_apply]
          exact (div_pos_of_neg_of_neg (by linarith) hay).le
        · simpa using hc j
      · funext r
        have h := congrFun hb' r
        simp only [hproj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply]
        have e1 : ∑ j, c j * (g j r - g j ⬝ᵥ y / (a ⬝ᵥ y) * a r)
            = ∑ j, c j * g j r - T / (a ⬝ᵥ y) * a r := by
          rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          ring
        rw [e1] at h
        have : (b ⬝ᵥ y - T) / (a ⬝ᵥ y) * a r = b ⬝ᵥ y / (a ⬝ᵥ y) * a r - T / (a ⬝ᵥ y) * a r := by
          ring
        rw [this]
        simp only [g] at h ⊢
        linarith
    · right
      refine ⟨y' - ((a ⬝ᵥ y') / (a ⬝ᵥ y)) • y, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          field_simp
          simp [a]
        · have := hy' j
          simp only [hproj, sub_dotProduct, smul_dotProduct, smul_eq_mul] at this
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          have e : f j.succ ⬝ᵥ y' - a ⬝ᵥ y' / (a ⬝ᵥ y) * (f j.succ ⬝ᵥ y)
              = g j ⬝ᵥ y' - g j ⬝ᵥ y / (a ⬝ᵥ y) * (a ⬝ᵥ y') := by
            simp only [g]; ring
          rw [e]; exact this
      · simp only [hproj, sub_dotProduct, smul_dotProduct, smul_eq_mul] at hby'
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have e : b ⬝ᵥ y' - a ⬝ᵥ y' / (a ⬝ᵥ y) * (b ⬝ᵥ y)
            = b ⬝ᵥ y' - b ⬝ᵥ y / (a ⬝ᵥ y) * (a ⬝ᵥ y') := by ring
        rw [e]; exact hby'

/-- Farkas' lemma for generators indexed by any finite type. -/
theorem tucker_farkas {ρ κ : Type*} [Fintype ρ] [Fintype κ] (f : κ → ρ → ℝ) (b : ρ → ℝ) :
    (∃ c : κ → ℝ, 0 ≤ c ∧ b = ∑ j, c j • f j) ∨
      ∃ y : ρ → ℝ, (∀ j, 0 ≤ f j ⬝ᵥ y) ∧ b ⬝ᵥ y < 0 := by
  classical
  set e := Fintype.equivFin κ
  rcases tucker_farkas_fin _ (f ∘ e.symm) b with ⟨c, hc, hb⟩ | ⟨y, hy, hby⟩
  · left
    refine ⟨c ∘ e, fun j => hc (e j), ?_⟩
    rw [hb, ← e.symm.sum_comp]
    simp
  · right
    exact ⟨y, fun j => by simpa using hy (e j), hby⟩

theorem tucker_skew_aux {ι : Type*} [Fintype ι] [Nonempty ι] (K : Matrix ι ι ℝ) (hK : Kᵀ = -K) :
    ∃ a : ι → ℝ, (0 ≤ a ∧ ∑ j, a j = 1) ∧ K *ᵥ a ≤ 0 ∧ ∀ i, 0 < a i - (K *ᵥ a) i := by
  classical
  have hT : ∀ y : ι → ℝ, ∀ j, ∑ r, K r j * y r = -(K *ᵥ y) j := by
    intro y j
    have h := congrFun (congrArg (· *ᵥ y) hK) j
    simp only [neg_mulVec, Pi.neg_apply] at h
    rw [← h]
    simp [mulVec, dotProduct, transpose_apply]
  have key : ∀ i, ∃ x : ι → ℝ, 0 ≤ x ∧ K *ᵥ x ≤ 0 ∧ 0 < x i - (K *ᵥ x) i := by
    intro i
    rcases tucker_farkas (fun o : ι ⊕ ι => Sum.elim (fun j r => K r j) (fun q => Pi.single q 1) o)
      (fun r => -K r i) with ⟨c, hc, hb⟩ | ⟨y, hy, hby⟩
    · have hr : ∀ r, -K r i = (K *ᵥ (c ∘ Sum.inl)) r + c (Sum.inr r) := by
        intro r
        have := congrFun hb r
        simp only [Finset.sum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
        rw [this]
        simp [mulVec, dotProduct, mul_comm]
      have hx : ∀ r, (K *ᵥ (Pi.single i 1 + c ∘ Sum.inl)) r = -c (Sum.inr r) := by
        intro r
        rw [mulVec_add, Pi.add_apply]
        have := hr r
        simp [mulVec_single_one]
        linarith
      refine ⟨Pi.single i 1 + c ∘ Sum.inl, ?_, ?_, ?_⟩
      · intro r
        have := hc (Sum.inl r)
        simp only [Pi.add_apply, Function.comp_apply, Pi.zero_apply] at this ⊢
        have : (0 : ℝ) ≤ Pi.single (M := fun _ => ℝ) i 1 r := by
          by_cases h : r = i <;> simp [Pi.single_apply, h]
        linarith
      · intro r
        rw [hx r]
        simpa using hc (Sum.inr r)
      · rw [hx i]
        have h1 := hc (Sum.inl i)
        have h2 := hc (Sum.inr i)
        simp only [Pi.zero_apply] at h1 h2
        simp
        linarith
    · refine ⟨y, fun r => ?_, fun j => ?_, ?_⟩
      · simpa [dotProduct, Pi.single_apply] using hy (Sum.inr r)
      · have := hy (Sum.inl j)
        simp only [Sum.elim_inl, dotProduct] at this
        rw [hT] at this
        simp only [Pi.zero_apply]
        linarith
      · have : ∑ r, -K r i * y r < 0 := by simpa [dotProduct] using hby
        simp only [neg_mul, Finset.sum_neg_distrib, hT, neg_neg] at this
        have h0 : 0 ≤ y i := by simpa [dotProduct, Pi.single_apply] using hy (Sum.inr i)
        linarith
  choose x hx0 hxK hxi using key
  set s : ι → ℝ := ∑ i, x i
  have hs0 : 0 ≤ s := fun j => by
    simp only [s, Finset.sum_apply]; exact Finset.sum_nonneg (fun i _ => hx0 i j)
  have hsK : ∀ j, (K *ᵥ s) j = ∑ i, (K *ᵥ x i) j := by
    intro j; simp [s, mulVec_sum, Finset.sum_apply]
  have hsK0 : K *ᵥ s ≤ 0 := fun j => by
    rw [hsK]; exact Finset.sum_nonpos (fun i _ => hxK i j)
  have hsj : ∀ j, 0 < s j - (K *ᵥ s) j := by
    intro j
    rw [hsK]
    simp only [s, Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine lt_of_lt_of_le (hxi j) ?_
    exact Finset.single_le_sum (f := fun i => x i j - (K *ᵥ x i) j)
      (fun i _ => by have := hx0 i j; have := hxK i j; simp only [Pi.zero_apply] at *; linarith)
      (Finset.mem_univ j)
  have hS : 0 < ∑ j, s j := by
    obtain ⟨j⟩ := ‹Nonempty ι›
    by_contra hneg
    have h0 : ∑ j, s j = 0 := le_antisymm (not_lt.mp hneg) (Finset.sum_nonneg (fun i _ => hs0 i))
    have hz : s = 0 := funext fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hs0 i)).mp h0 i (Finset.mem_univ i)
    have := hsj j
    rw [hz] at this
    simp at this
  refine ⟨(∑ j, s j)⁻¹ • s, ⟨fun j => ?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simpa using mul_nonneg (inv_nonneg.mpr hS.le) (hs0 j)
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hS.ne'
  · rw [mulVec_smul]
    simpa using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hS.le) (hsK0 j)
  · rw [mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
    exact mul_pos (inv_pos.mpr hS) (hsj j)

/-- For skew `B`, the quadratic form vanishes: `x ⬝ (B x) = 0`. -/
theorem skew_quad_zero {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (hB : Bᵀ = -B)
    (x : ι → ℝ) : x ⬝ᵥ (B *ᵥ x) = 0 := by
  have h : x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (Bᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hB, neg_mulVec, dotProduct_neg] at h
  linarith

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (B : Matrix ι ι ℝ)
    (hB : Bᵀ = -B) :
    (∀ v : ℝ, IsGameValue B v ↔ v = 0) ∧
      ∀ (y : ι → ℝ) (u : ℝ), IsMaxMinStrategy B y u → u = 0 := by
  -- every (7)-feasible bound is nonnegative
  have L1 : ∀ (x : ι → ℝ) (v : ℝ), (0 ≤ x ∧ ∑ j, x j = 1 ∧ B *ᵥ x ≤ fun _ => v) → 0 ≤ v := by
    rintro x v ⟨hx0, hx1, hxv⟩
    have h := skew_quad_zero B hB x
    have : x ⬝ᵥ (B *ᵥ x) ≤ ∑ i, x i * v :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxv i) (hx0 i)
    rw [← Finset.sum_mul, hx1] at this
    linarith
  -- every (8)-feasible bound is nonpositive
  have L2 : ∀ (y : ι → ℝ) (u : ℝ), (0 ≤ y ∧ ∑ i, y i = 1 ∧ (fun _ => u) ≤ y ᵥ* B) → u ≤ 0 := by
    rintro y u ⟨hy0, hy1, hyu⟩
    have h := skew_quad_zero B hB y
    rw [dotProduct_mulVec] at h
    have : ∑ j, u * y j ≤ (y ᵥ* B) ⬝ᵥ y :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hyu j) (hy0 j)
    rw [← Finset.mul_sum, hy1] at this
    linarith
  obtain ⟨a, ha, haB, -⟩ := tucker_skew_aux B hB
  have haB' : (fun _ => (0 : ℝ)) ≤ a ᵥ* B := by
    intro j
    have h : a ᵥ* B = Bᵀ *ᵥ a := (mulVec_transpose B a).symm
    rw [h, hB, neg_mulVec]
    simpa using haB j
  have hmin : IsMinMaxStrategy B a 0 := ⟨⟨ha.1, ha.2, haB⟩, fun x' v' h => L1 x' v' h⟩
  refine ⟨fun v => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, hx, hxmin⟩
    exact le_antisymm (hxmin a 0 ⟨ha.1, ha.2, haB⟩) (L1 x v hx)
  · rintro rfl; exact ⟨a, hmin⟩
  · rintro y u ⟨hy, hymax⟩
    exact le_antisymm (L2 y u hy) (hymax a 0 ⟨ha.1, ha.2, haB'⟩)
