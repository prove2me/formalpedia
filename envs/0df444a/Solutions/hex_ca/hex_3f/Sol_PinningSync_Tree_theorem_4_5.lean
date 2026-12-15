-- Prove2me | solution 1 for PinningSync.Tree.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:57:55.012862+00:00
-- url     : https://prove2.me/submissions/d8d1c638-4c4d-415e-9836-8068d2c0ab54

import Mathlib
import Definitions.hex_ba.hex_89.Def_PinningSync_Tree_Setting

open Matrix Kronecker Filter Topology
open PinningSync.Tree

theorem coer_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ x : ι → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => by simp [dotProduct]⟩
  set S : Set (ι → ℝ) := {x | x ⬝ᵥ x = 1} with hS
  have hcl : IsClosed S := by
    apply isClosed_eq _ continuous_const
    simp only [dotProduct]
    fun_prop
  have hbd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
    intro x hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i * x i ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h2 : x ⬝ᵥ x = 1 := hx
    rw [Real.norm_eq_abs]
    apply abs_le_one_iff_mul_self_le_one.mpr
    linarith
  have hcp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hcl hbd
  obtain ⟨i0⟩ := hι
  have hne : S.Nonempty := ⟨Pi.single i0 1, by simp [hS, dotProduct, Pi.single_apply]⟩
  have hcont : Continuous (fun x : ι → ℝ => x ⬝ᵥ (A *ᵥ x)) := by
    simp only [dotProduct, mulVec]
    fun_prop
  obtain ⟨x0, hx0, hmin⟩ := hcp.exists_isMinOn hne hcont.continuousOn
  have hx0' : x0 ⬝ᵥ x0 = 1 := hx0
  have hx0ne : x0 ≠ 0 := by
    rintro rfl
    simp at hx0'
  have hpos : 0 < x0 ⬝ᵥ (A *ᵥ x0) := by
    have := hA.dotProduct_mulVec_pos hx0ne
    simpa using this
  refine ⟨x0 ⬝ᵥ (A *ᵥ x0), hpos, fun x => ?_⟩
  by_cases hx : x ⬝ᵥ x = 0
  · have : x = 0 := dotProduct_self_eq_zero.mp hx
    subst this
    simp
  · have hxp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg x) (Ne.symm hx)
    set r := Real.sqrt (x ⬝ᵥ x) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr hxp
    have hr2 : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hxp.le
    have hu : ((1 / r) • x) ∈ S := by
      show ((1 / r) • x) ⬝ᵥ ((1 / r) • x) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
      field_simp
    have := hmin hu
    have this : x0 ⬝ᵥ (A *ᵥ x0) ≤ ((1 / r) • x) ⬝ᵥ (A *ᵥ ((1 / r) • x)) := this
    have e : ((1 / r) • x) ⬝ᵥ (A *ᵥ ((1 / r) • x)) = (1 / r) * (1 / r) * (x ⬝ᵥ (A *ᵥ x)) := by
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e] at this
    have h3 : (x0 ⬝ᵥ (A *ᵥ x0)) * (r * r) ≤ x ⬝ᵥ (A *ᵥ x) := by
      have := mul_le_mul_of_nonneg_left this (mul_self_nonneg r)
      have e2 : r * r * ((1 / r) * (1 / r) * (x ⬝ᵥ (A *ᵥ x))) = x ⬝ᵥ (A *ᵥ x) := by
        field_simp
      linarith
    rw [← hr2]; linarith

theorem block_ineq {N M : ℕ} (blk : Fin N → Fin M) (Gbar : Matrix (Fin N) (Fin N) ℝ)
    (π : Fin N → ℝ) (j : Fin M) {m : ℝ}
    (hm : ∀ y : Blk blk j → ℝ, m * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((-(diagonal (fun a : Blk blk j => π a.val)
            * Gbar.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val
          + (Gbar.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val)ᵀ
            * diagonal (fun a : Blk blk j => π a.val))) *ᵥ y)) (z : Fin N → ℝ) :
    m * ∑ i, (if blk i = j then z i * z i else 0) ≤
      ∑ i, ∑ l, if blk i = j ∧ blk l = j then z i * (-(π i * Gbar i l + Gbar l i * π l)) * z l else 0 := by
  have h := hm (fun a => z a.val)
  have e1 : ∑ i, (if blk i = j then z i * z i else 0) = ∑ a : Blk blk j, z a.val * z a.val := by
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (fun i => blk i = j)) (p := fun i => blk i = j) (by simp) (fun i => z i * z i)]
  have e2 : ∑ i, ∑ l, (if blk i = j ∧ blk l = j then z i * (-(π i * Gbar i l + Gbar l i * π l)) * z l else 0)
      = ∑ a : Blk blk j, ∑ b : Blk blk j, z a.val * (-(π a.val * Gbar a.val b.val + Gbar b.val a.val * π b.val)) * z b.val := by
    have : ∀ i, (∑ l, (if blk i = j ∧ blk l = j then z i * (-(π i * Gbar i l + Gbar l i * π l)) * z l else 0))
        = if blk i = j then ∑ b : Blk blk j, z i * (-(π i * Gbar i b.val + Gbar b.val i * π b.val)) * z b.val else 0 := by
      intro i
      by_cases hi : blk i = j
      · simp only [hi, true_and, if_true]
        rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (fun l => blk l = j)) (p := fun l => blk l = j) (by simp) (fun l => z i * (-(π i * Gbar i l + Gbar l i * π l)) * z l)]
      · simp [hi]
    simp_rw [this]
    rw [← Finset.sum_filter, Finset.sum_subtype (Finset.univ.filter (fun i => blk i = j)) (p := fun i => blk i = j) (by simp) (fun i => ∑ b : Blk blk j, z i * (-(π i * Gbar i b.val + Gbar b.val i * π b.val)) * z b.val)]
  rw [e1, e2]
  refine le_of_le_of_eq h ?_
  simp [dotProduct, mulVec, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem young_aux (D1 D2 a b r δ B q : ℝ) (hr : 0 < r) (hδ : δ ≤ r ^ 2) (hD1 : 0 ≤ D1)
    (hD2 : D2 ≤ δ * D1) (hD2n : 0 ≤ D2) (hB : 0 ≤ B) (hq : |q| ≤ B * D2) :
    -(B * r / 2 * (D1 * a ^ 2 + D2 * b ^ 2)) ≤ a * q * b := by
  have h1 : D2 ≤ r ^ 2 * D1 := hD2.trans (by nlinarith)
  have h2 : 2 * r * D2 * (|a| * |b|) ≤ r ^ 2 * (D1 * a ^ 2 + D2 * b ^ 2) := by
    have h0 : 0 ≤ D2 * (r * |b| - |a|) ^ 2 := by positivity
    have h3 : D2 * a ^ 2 ≤ r ^ 2 * D1 * a ^ 2 := by nlinarith [sq_nonneg a]
    have e : (r * |b| - |a|) ^ 2 = r ^ 2 * b ^ 2 - 2 * r * (|a| * |b|) + a ^ 2 := by
      rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [e] at h0
    nlinarith
  have h4 : D2 * (|a| * |b|) ≤ r / 2 * (D1 * a ^ 2 + D2 * b ^ 2) := by
    have : r * (2 * D2 * (|a| * |b|)) ≤ r * (r * (D1 * a ^ 2 + D2 * b ^ 2)) := by nlinarith
    have := le_of_mul_le_mul_left this hr
    nlinarith
  have h5 : |a * q * b| ≤ B * (D2 * (|a| * |b|)) := by
    rw [abs_mul, abs_mul]
    have : 0 ≤ |a| * |b| := by positivity
    nlinarith [abs_nonneg q, abs_nonneg a, abs_nonneg b]
  have h6 : B * (D2 * (|a| * |b|)) ≤ B * (r / 2 * (D1 * a ^ 2 + D2 * b ^ 2)) :=
    mul_le_mul_of_nonneg_left h4 hB
  have := neg_abs_le (a * q * b)
  nlinarith

theorem lemma44 {N M : ℕ} (blk : Fin N → Fin M) (Gbar : Matrix (Fin N) (Fin N) ℝ)
    (hGbar : ∀ i j, blk i < blk j → Gbar i j = 0) (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (h44 : ∀ j : Fin M,
      (-(diagonal (fun a : Blk blk j => π a.val)
            * Gbar.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val
          + (Gbar.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val)ᵀ
            * diagonal (fun a : Blk blk j => π a.val))).PosDef) :
    ∃ Δ : Fin M → ℝ, (∀ j, 0 < Δ j) ∧
      (-(diagonal (fun i => Δ (blk i) * π i) * Gbar
          + Gbarᵀ * diagonal (fun i => Δ (blk i) * π i))).PosDef := by
  classical
  have hex := fun j => coer_aux _ (h44 j)
  choose mj hmj hmj' using hex
  set m : ℝ := 1 / (1 + ∑ j, 1 / mj j) with hm
  have hsum_nn : 0 ≤ ∑ j, 1 / mj j := Finset.sum_nonneg fun j _ => (one_div_pos.mpr (hmj j)).le
  have hmpos : 0 < m := by rw [hm]; positivity
  have hm_le : ∀ j, m ≤ mj j := by
    intro j
    have h1 : 1 / mj j ≤ ∑ j, 1 / mj j :=
      Finset.single_le_sum (f := fun j => 1 / mj j) (fun j _ => (one_div_pos.mpr (hmj j)).le) (Finset.mem_univ j)
    rw [hm, div_le_iff₀ (by positivity)]
    have : 1 ≤ mj j * (1 + ∑ j, 1 / mj j) := by
      have : mj j * (1 / mj j) = 1 := mul_one_div_cancel (hmj j).ne'
      nlinarith [hmj j]
    linarith
  have hblock : ∀ (j : Fin M) (z : Fin N → ℝ), m * ∑ i, (if blk i = j then z i * z i else 0) ≤
      ∑ i, ∑ l, if blk i = j ∧ blk l = j then z i * (-(π i * Gbar i l + Gbar l i * π l)) * z l else 0 := by
    intro j z
    refine block_ineq blk Gbar π j (fun y => ?_) z
    have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact (mul_le_mul_of_nonneg_right (hm_le j) hyy).trans (hmj' j y)
  -- constants
  set B : ℝ := ∑ i, ∑ l, |π i * Gbar i l| with hBdef
  have hBnn : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _
  have hB : ∀ i l, |π i * Gbar i l| ≤ B := by
    intro i l
    calc |π i * Gbar i l| ≤ ∑ l, |π i * Gbar i l| :=
          Finset.single_le_sum (f := fun l => |π i * Gbar i l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)
      _ ≤ B := Finset.single_le_sum (f := fun i => ∑ l, |π i * Gbar i l|)
          (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)
  set r : ℝ := m / (2 * (B * N + 1)) with hrdef
  have hBN : 0 ≤ B * N := by positivity
  have hrpos : 0 < r := by rw [hrdef]; positivity
  have hrm : r * (2 * (B * N + 1)) = m := by rw [hrdef]; field_simp
  have hBrN : B * r * N ≤ m / 2 := by nlinarith
  set δ : ℝ := min 1 (r ^ 2) with hδdef
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδr : δ ≤ r ^ 2 := min_le_right _ _
  set Δ : Fin M → ℝ := fun j => δ ^ (j : ℕ) with hΔdef
  have hΔpos : ∀ j, 0 < Δ j := fun j => pow_pos hδpos _
  have hΔlt : ∀ i j : Fin M, i < j → Δ j ≤ δ * Δ i := by
    intro i j hij
    have : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    calc Δ j = δ ^ (j : ℕ) := rfl
      _ ≤ δ ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one hδpos.le hδ1 this
      _ = δ * Δ i := by rw [pow_succ]; simp only [hΔdef]; ring
  refine ⟨Δ, hΔpos, ?_⟩
  set W : Fin N → ℝ := fun i => Δ (blk i) * π i with hW
  have hQ : ∀ i l, (-(diagonal W * Gbar + Gbarᵀ * diagonal W)) i l = -(W i * Gbar i l + Gbar l i * W l) := by
    intro i l
    simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.transpose_apply]
  have hherm : (-(diagonal W * Gbar + Gbarᵀ * diagonal W)).IsHermitian := by
    ext i l
    rw [Matrix.conjTranspose_apply, hQ, hQ]
    simp only [star_trivial]
    ring
  have hform : ∀ x : Fin N → ℝ, x ⬝ᵥ ((-(diagonal W * Gbar + Gbarᵀ * diagonal W)) *ᵥ x) =
      ∑ i, ∑ l, x i * (-(W i * Gbar i l + Gbar l i * W l)) * x l := by
    intro x
    simp only [dotProduct, mulVec, hQ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have key : ∀ x : Fin N → ℝ, (m / 2) * ∑ i, Δ (blk i) * (x i * x i) ≤
      x ⬝ᵥ ((-(diagonal W * Gbar + Gbarᵀ * diagonal W)) *ᵥ x) := by
    intro x
    rw [hform]
    set T : Fin N → Fin N → ℝ := fun i l => x i * (-(W i * Gbar i l + Gbar l i * W l)) * x l with hT
    set S : ℝ := ∑ i, Δ (blk i) * (x i * x i) with hS
    -- same-block and cross parts
    set s : Fin N → Fin N → ℝ := fun i l => if blk i = blk l then T i l else 0 with hs
    set c : Fin N → Fin N → ℝ := fun i l => if blk i = blk l then 0 else T i l with hc
    have hsc : ∀ i l, T i l = s i l + c i l := by
      intro i l; simp only [hs, hc]; split_ifs <;> simp
    -- cross bound
    have hcb : ∀ i l, -(B * r / 2 * (Δ (blk i) * x i ^ 2 + Δ (blk l) * x l ^ 2)) ≤ c i l := by
      intro i l
      by_cases h : blk i = blk l
      · simp only [hc, h, if_true]
        have := hΔpos (blk l)
        have : 0 ≤ B * r / 2 * (Δ (blk l) * x i ^ 2 + Δ (blk l) * x l ^ 2) := by positivity
        linarith
      · simp only [hc, h, if_false]
        rcases lt_or_gt_of_ne h with hlt | hlt
        · have hg : Gbar i l = 0 := hGbar i l hlt
          have hq : |-(Δ (blk l) * (π l * Gbar l i))| ≤ B * Δ (blk l) := by
            rw [abs_neg, abs_mul, abs_of_pos (hΔpos _)]
            have := hB l i
            nlinarith [hΔpos (blk l)]
          have := young_aux (Δ (blk i)) (Δ (blk l)) (x i) (x l) r δ B _ hrpos hδr (hΔpos _).le
            (hΔlt _ _ hlt) (hΔpos _).le hBnn hq
          have e : T i l = x i * (-(Δ (blk l) * (π l * Gbar l i))) * x l := by
            simp only [hT, hW, hg]; ring
          rw [e]; exact this
        · have hg : Gbar l i = 0 := hGbar l i hlt
          have hq : |-(Δ (blk i) * (π i * Gbar i l))| ≤ B * Δ (blk i) := by
            rw [abs_neg, abs_mul, abs_of_pos (hΔpos _)]
            have := hB i l
            nlinarith [hΔpos (blk i)]
          have := young_aux (Δ (blk l)) (Δ (blk i)) (x l) (x i) r δ B _ hrpos hδr (hΔpos _).le
            (hΔlt _ _ hlt) (hΔpos _).le hBnn hq
          have e : T i l = x l * (-(Δ (blk i) * (π i * Gbar i l))) * x i := by
            simp only [hT, hW, hg]; ring
          rw [e]; nlinarith
    have hcross : -(B * r * N * S) ≤ ∑ i, ∑ l, c i l := by
      have h1 : ∑ i, ∑ l, -(B * r / 2 * (Δ (blk i) * x i ^ 2 + Δ (blk l) * x l ^ 2)) ≤ ∑ i, ∑ l, c i l :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hcb i l
      have hsum2 : ∀ a : Fin N → ℝ, ∑ i, ∑ l, (a i + a l) = 2 * N * ∑ i, a i := by
        intro a
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring
      have h2 : ∑ i, ∑ l, -(B * r / 2 * (Δ (blk i) * x i ^ 2 + Δ (blk l) * x l ^ 2)) = -(B * r * N * S) := by
        have e : ∀ i l, -(B * r / 2 * (Δ (blk i) * x i ^ 2 + Δ (blk l) * x l ^ 2)) =
            (-(B * r / 2)) * ((Δ (blk i) * (x i * x i)) + (Δ (blk l) * (x l * x l))) := by
          intro i l; ring
        simp_rw [e]
        simp_rw [← Finset.mul_sum]
        rw [hsum2 (fun i => Δ (blk i) * (x i * x i))]
        ring
      linarith
    -- same part
    have hsame : m * S ≤ ∑ i, ∑ l, s i l := by
      have hs' : ∀ i l, s i l = ∑ j, if blk i = j ∧ blk l = j then Δ j * (x i * (-(π i * Gbar i l + Gbar l i * π l)) * x l) else 0 := by
        intro i l
        by_cases h : blk i = blk l
        · have : s i l = Δ (blk i) * (x i * (-(π i * Gbar i l + Gbar l i * π l)) * x l) := by
            simp only [hs, h, if_true, hT, hW]; ring
          rw [this]
          rw [Finset.sum_eq_single (blk i)]
          · simp [h]
          · intro j _ hj
            have : ¬ (blk i = j ∧ blk l = j) := fun hh => hj (hh.1.symm)
            simp [this]
          · simp
        · have : s i l = 0 := by simp [hs, h]
          rw [this]
          symm
          apply Finset.sum_eq_zero
          intro j _
          have : ¬ (blk i = j ∧ blk l = j) := fun hh => h (hh.1.trans hh.2.symm)
          simp [this]
      simp_rw [hs']
      have hsw : ∀ f : Fin N → Fin N → Fin M → ℝ, ∑ i, ∑ l, ∑ j, f i l j = ∑ j, ∑ i, ∑ l, f i l j := by
        intro f
        calc ∑ i, ∑ l, ∑ j, f i l j = ∑ i, ∑ j, ∑ l, f i l j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ j, ∑ i, ∑ l, f i l j := Finset.sum_comm
      rw [hsw]
      have hS' : S = ∑ j, Δ j * ∑ i, (if blk i = j then x i * x i else 0) := by
        rw [hS]
        calc ∑ i, Δ (blk i) * (x i * x i) = ∑ i, ∑ j, Δ j * (if blk i = j then x i * x i else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single (blk i)]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · simp
          _ = ∑ j, Δ j * ∑ i, (if blk i = j then x i * x i else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
      rw [hS', Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := hblock j x
      have hd := hΔpos j
      have e : ∑ i, ∑ l, (if blk i = j ∧ blk l = j then Δ j * (x i * (-(π i * Gbar i l + Gbar l i * π l)) * x l) else 0)
          = Δ j * ∑ i, ∑ l, (if blk i = j ∧ blk l = j then x i * (-(π i * Gbar i l + Gbar l i * π l)) * x l else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
      rw [e]
      nlinarith
    have hfin : ∑ i, ∑ l, T i l = ∑ i, ∑ l, s i l + ∑ i, ∑ l, c i l := by
      simp only [hsc, Finset.sum_add_distrib]
    show (m / 2) * S ≤ ∑ i, ∑ l, T i l
    have hSnn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (hΔpos _).le (mul_self_nonneg _)
    nlinarith
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun x hx => ?_⟩
  have hx' : star x = x := by ext i; simp
  rw [hx']
  refine lt_of_lt_of_le ?_ (key x)
  have : ∃ i, x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext hcon)
  obtain ⟨i0, hi0⟩ := this
  have : 0 < ∑ i, Δ (blk i) * (x i * x i) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hΔpos _).le (mul_self_nonneg _))
      ⟨i0, Finset.mem_univ _, mul_pos (hΔpos _) (mul_self_pos.mpr hi0)⟩
  positivity

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem prod_psd {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) (h : Commute A B) : (A * B).PosSemidef := by
  have := Commute.mul_nonneg (a := A) (b := B) hA.nonneg hB.nonneg h
  exact this.posSemidef

theorem qt {n : Type*} [Fintype n] (M : Matrix n n ℝ) (v : n → ℝ) :
    v ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]

theorem keyK {n : ℕ} (K Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : Γ.PosDef) (hKΓ : K * Γ = Γ * K) (θ : ℝ)
    (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((K * Γ) *ᵥ v) ≤ θ * (v ⬝ᵥ (Γ *ᵥ v)) := by
  have hΓs : Γᵀ = Γ := hΓ.isHermitian.eq
  set Ks : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (K + Kᵀ) with hKs
  set C : Matrix (Fin n) (Fin n) ℝ := θ • (1 : Matrix (Fin n) (Fin n) ℝ) - Ks with hC
  have hKtΓ : Γ * Kᵀ = Kᵀ * Γ := by
    have := congrArg Matrix.transpose hKΓ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hΓs] at this
    exact this
  have hCs : Cᵀ = C := by
    simp [hC, hKs, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add, add_comm]
  have hCpsd : C.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hCs) fun x => ?_
    have h1 := hθ.1 x
    simp only [hC, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, star_trivial, smul_eq_mul] at *
    linarith
  have hcomm : Commute Γ C := by
    show Γ * C = C * Γ
    simp only [hC, hKs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_add, Matrix.add_mul, hKΓ, hKtΓ]
  have hp := (prod_psd Γ C hΓ.posSemidef hCpsd hcomm).dotProduct_mulVec_nonneg v
  simp only [star_trivial] at hp
  have e1 : v ⬝ᵥ ((Γ * C) *ᵥ v) = θ * (v ⬝ᵥ (Γ *ᵥ v)) - v ⬝ᵥ ((Γ * Ks) *ᵥ v) := by
    simp only [hC, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have e2 : v ⬝ᵥ ((Γ * Ks) *ᵥ v) = v ⬝ᵥ ((K * Γ) *ᵥ v) := by
    have h3 : v ⬝ᵥ ((Γ * Kᵀ) *ᵥ v) = v ⬝ᵥ ((K * Γ) *ᵥ v) := by
      rw [← qt (Γ * Kᵀ) v, Matrix.transpose_mul, Matrix.transpose_transpose, hΓs]
    simp only [hKs, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add, smul_eq_mul, h3, ← hKΓ]
    ring
  linarith

theorem kron_form {N n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N → Fin n → ℝ) :
    (fun p : Fin N × Fin n => u p.1 p.2) ⬝ᵥ ((M ⊗ₖ Γ) *ᵥ fun p : Fin N × Fin n => u p.1 p.2)
      = ∑ i, ∑ j, M i j * (u i ⬝ᵥ (Γ *ᵥ u j)) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem dvec {N n : ℕ} (e : Fin n → ℝ) (c : ℝ) (G : Fin N → ℝ) (Γ : Matrix (Fin n) (Fin n) ℝ) (y : Fin N → Fin n → ℝ) :
    e ⬝ᵥ (c • ∑ j, G j • (Γ *ᵥ y j)) = c * ∑ j, G j * (e ⬝ᵥ (Γ *ᵥ y j)) := by
  simp [dotProduct, Finset.sum_apply, Finset.mul_sum, Finset.sum_comm (γ := Fin N), mul_left_comm]

theorem display410 {N n M : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (K Γ : Matrix (Fin n) (Fin n) ℝ) (hA1 : PinningSync.Strong.Assumption1 f K Γ) (hΓ : Γ.PosDef)
    (hKΓ : K * Γ = Γ * K) (θ : ℝ) (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) (c : ℝ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : PinningSync.Strong.IsCouplingMatrix G) (d : Fin N → ℝ)
    (blk : Fin N → Fin M) (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (Δ : Fin M → ℝ) (hΔ : ∀ j, 0 < Δ j)
    (s : ℝ → Fin n → ℝ) (x : ℝ → Fin N → Fin n → ℝ)
    (hs : PinningSync.Strong.IsIsolatedSolution f s) (hx : PinningSync.Strong.IsControlledSolution f c G Γ d s x) :
    let e : ℝ → Fin N → Fin n → ℝ := fun t i => x t i - s t
    let w : Fin N → ℝ := fun i => Δ (blk i) * π i
    let V : ℝ → ℝ := fun t => ∑ i, w i * (e t i ⬝ᵥ e t i)
    let Gbar : Matrix (Fin N) (Fin N) ℝ := G - diagonal d
    let A : Matrix (Fin N) (Fin N) ℝ := c • Gbar + θ • (1 : Matrix (Fin N) (Fin N) ℝ)
    let Mq : Matrix (Fin N) (Fin N) ℝ := diagonal w * A + Aᵀ * diagonal w
    ∀ t : ℝ, 0 ≤ t → ∃ v : ℝ, HasDerivWithinAt V v (Set.Ici 0) t ∧
      v ≤ (fun p : Fin N × Fin n => e t p.1 p.2) ⬝ᵥ
        ((Mq ⊗ₖ Γ) *ᵥ fun p : Fin N × Fin n => e t p.1 p.2) := by
  intro e w V Gbar A Mq t ht
  have hrow : ∀ i, ∑ j, G i j = 0 := hG.2
  have hΓs : Γᵀ = Γ := hΓ.isHermitian.eq
  set xd : Fin N → Fin n → ℝ := fun i => f (x t i) t + c • ∑ j, G i j • (Γ *ᵥ x t j)
    - (c * d i) • (Γ *ᵥ (x t i - s t)) with hxd
  have hei : ∀ i, HasDerivWithinAt (fun τ => e τ i) (xd i - f (s t) t) (Set.Ici 0) t :=
    fun i => (hx i t ht).sub (hs t ht)
  have hVi : ∀ i, HasDerivWithinAt (fun τ => e τ i ⬝ᵥ e τ i) (2 * (e t i ⬝ᵥ (xd i - f (s t) t))) (Set.Ici 0) t := by
    intro i
    have h1 : ∀ a ∈ Finset.univ, HasDerivWithinAt (fun τ => e τ i a * e τ i a)
        ((xd i - f (s t) t) a * e t i a + e t i a * (xd i - f (s t) t) a) (Set.Ici 0) t :=
      fun a _ => ((hasDerivWithinAt_pi.mp (hei i)) a).mul ((hasDerivWithinAt_pi.mp (hei i)) a)
    refine (HasDerivWithinAt.fun_sum h1).congr_deriv ?_
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by simp only [Pi.sub_apply]; ring
  have hV : HasDerivWithinAt V (∑ i, w i * (2 * (e t i ⬝ᵥ (xd i - f (s t) t)))) (Set.Ici 0) t := by
    have := HasDerivWithinAt.fun_sum (fun i (_ : i ∈ Finset.univ) => (hVi i).const_mul (w i))
    exact this
  refine ⟨_, hV, ?_⟩
  rw [kron_form]
  set q : Fin N → Fin N → ℝ := fun i j => e t i ⬝ᵥ (Γ *ᵥ e t j) with hq
  have hqsym : ∀ i j, q i j = q j i := by
    intro i j
    simp only [hq]
    rw [dotProduct_mulVec, ← mulVec_transpose, hΓs, dotProduct_comm]
  have hxe : ∀ j, x t j = e t j + s t := fun j => by simp [e]
  have hw : ∀ i, 0 < w i := fun i => by
    simp only [w]; exact mul_pos (hΔ _) (hπ i)
  have hi : ∀ i, e t i ⬝ᵥ (xd i - f (s t) t) ≤ θ * q i i + c * (∑ j, G i j * q i j - d i * q i i) := by
    intro i
    have h1 : e t i ⬝ᵥ (f (x t i) t - f (s t) t) ≤ θ * q i i := by
      have := hA1 t ht (x t i) (s t)
      have h2 := keyK K Γ hΓ hKΓ θ hθ (x t i - s t)
      exact this.trans h2
    have h3 : e t i ⬝ᵥ (c • ∑ j, G i j • (Γ *ᵥ x t j)) = c * ∑ j, G i j * q i j := by
      rw [dvec]
      congr 1
      have : ∀ j, e t i ⬝ᵥ (Γ *ᵥ x t j) = q i j + e t i ⬝ᵥ (Γ *ᵥ s t) := by
        intro j
        rw [hxe j, mulVec_add, dotProduct_add]
      simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hrow i]
      ring
    have h4 : e t i ⬝ᵥ ((c * d i) • (Γ *ᵥ (x t i - s t))) = c * d i * q i i := by
      rw [dotProduct_smul]; rfl
    have : xd i - f (s t) t = (f (x t i) t - f (s t) t) + c • ∑ j, G i j • (Γ *ᵥ x t j)
        - (c * d i) • (Γ *ᵥ (x t i - s t)) := by
      simp only [hxd]; abel
    rw [this, dotProduct_sub, dotProduct_add, h3, h4]
    nlinarith
  have hMq : ∀ i j, Mq i j = w i * A i j + A j i * w j := by
    intro i j
    simp [Mq, Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hA : ∀ i j, A i j = c * (G i j - if i = j then d i else 0) + if i = j then θ else 0 := by
    intro i j
    simp [A, Gbar, Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  have hS1 : ∀ i, ∑ j, w i * A i j * q i j = w i * (c * (∑ j, G i j * q i j - d i * q i i) + θ * q i i) := by
    intro i
    have : ∀ j, w i * A i j * q i j = w i * (c * (G i j * q i j) - (if i = j then c * (d i * q i j) else 0)
        + (if i = j then θ * q i j else 0)) := by
      intro j
      rw [hA]
      split_ifs <;> ring
    simp_rw [this]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hS2 : ∑ i, ∑ j, A j i * w j * q i j = ∑ i, ∑ j, w i * A i j * q i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hqsym j i]; ring
  have hR : ∑ i, ∑ j, Mq i j * q i j = ∑ i, 2 * (w i * (c * (∑ j, G i j * q i j - d i * q i i) + θ * q i i)) := by
    simp_rw [hMq, add_mul, Finset.sum_add_distrib]
    rw [hS2]
    simp_rw [hS1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hR]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (hi i) (hw i).le
  nlinarith


theorem solution {N n M : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (hf : ContDiffOn ℝ 1 (fun p : (Fin n → ℝ) × ℝ => f p.1 p.2) (Set.univ ×ˢ Set.Ici 0))
    (K Γ : Matrix (Fin n) (Fin n) ℝ) (hA1 : PinningSync.Strong.Assumption1 f K Γ) (hΓ : Γ.PosDef)
    (hKΓ : K * Γ = Γ * K) (θ : ℝ) (hθ : PinningSync.Strong.IsLamMax ((1 / 2 : ℝ) • (K + Kᵀ)) θ) (hθ0 : 0 ≤ θ)
    (c : ℝ) (G : Matrix (Fin N) (Fin N) ℝ) (hG : PinningSync.Strong.IsCouplingMatrix G)
    (d : Fin N → ℝ) (hd : ∀ i, 0 ≤ d i) (hst : HasLeaderSpanningTree G d)
    (blk : Fin N → Fin M) (hsurj : Function.Surjective blk)
    (hblk : IsBlockLowerTriangular G blk) (hscc : BlocksStronglyConnected G blk)
    (π : Fin N → ℝ) (hπ : ∀ i, 0 < π i)
    (hπA : ∀ j, Matrix.vecMul (fun a : Blk blk j => π a.val) (Ablk G blk j) = 0)
    (h48 : ∀ j, cond48 θ c G d π blk j) :
    ∀ (s : ℝ → Fin n → ℝ) (x : ℝ → Fin N → Fin n → ℝ),
      PinningSync.Strong.IsIsolatedSolution f s → PinningSync.Strong.IsControlledSolution f c G Γ d s x → PinningSync.Strong.GloballySynchronized s x := by
  intro s x hs hx
  classical
  set A : Matrix (Fin N) (Fin N) ℝ := c • (G - diagonal d) + θ • (1 : Matrix (Fin N) (Fin N) ℝ) with hAdef
  have hAlow : ∀ i j, blk i < blk j → A i j = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    have hG0 : G i j = 0 := by
      rcases (hG.1 i j hne).lt_or_eq with h | h
      · exact absurd (hblk i j hne h) (not_le.mpr hij)
      · exact h.symm
    simp [hAdef, hne, hG0, Matrix.diagonal_apply, Matrix.one_apply]
  have h44 : ∀ j : Fin M, (-(diagonal (fun a : Blk blk j => π a.val)
            * A.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val
          + (A.submatrix (Subtype.val : Blk blk j → Fin N) Subtype.val)ᵀ
            * diagonal (fun a : Blk blk j => π a.val))).PosDef := by
    intro j
    have := h48 j
    unfold cond48 Pitil Gtil at this
    convert this using 2
    ext a b
    simp [hAdef, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.transpose_apply]
    by_cases hab : a = b
    · have hv : a.val = b.val := congrArg Subtype.val hab
      simp only [hab, hv, if_true]; ring
    · have hv : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      simp only [hab, hv, if_false]; ring
  obtain ⟨Δ, hΔ, hQ⟩ := lemma44 blk A hAlow π hπ h44
  set w : Fin N → ℝ := fun i => Δ (blk i) * π i with hw
  have hwpos : ∀ i, 0 < w i := fun i => mul_pos (hΔ _) (hπ i)
  set e : ℝ → Fin N → Fin n → ℝ := fun t i => x t i - s t with he
  set V : ℝ → ℝ := fun t => ∑ i, w i * (e t i ⬝ᵥ e t i) with hV
  have hD := display410 f K Γ hA1 hΓ hKΓ θ hθ c G hG d blk π hπ Δ hΔ s x hs hx
  have hPD := Matrix.PosDef.kronecker hQ hΓ
  obtain ⟨lam, hlam, hlam'⟩ := coer_aux _ hPD
  set W : ℝ := ∑ i, w i with hWdef
  have hWnn : 0 ≤ W := Finset.sum_nonneg fun i _ => (hwpos i).le
  set κ : ℝ := lam / (W + 1) with hκdef
  have hκ : 0 < κ := by rw [hκdef]; positivity
  have hV0 : ∀ t, 0 ≤ V t := fun t =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hwpos i).le (Finset.sum_nonneg fun a _ => mul_self_nonneg _)
  have hdiff : ∀ t, 0 ≤ t → ∃ v, HasDerivWithinAt V v (Set.Ici 0) t ∧ v ≤ -(κ * V t) := by
    intro t ht
    obtain ⟨v, hv, hvle⟩ := hD t ht
    refine ⟨v, hv, hvle.trans ?_⟩
    set ε : Fin N × Fin n → ℝ := fun p => e t p.1 p.2 with hε
    have hneg : ((diagonal w * A + Aᵀ * diagonal w) ⊗ₖ Γ) =
        -((-(diagonal w * A + Aᵀ * diagonal w)) ⊗ₖ Γ) := by
      ext p q
      simp [Matrix.kroneckerMap_apply]
      ring
    have hεε : ε ⬝ᵥ ε = ∑ i, (e t i ⬝ᵥ e t i) := by
      simp [hε, dotProduct, Fintype.sum_prod_type]
    have h1 := hlam' ε
    have h2 : ε ⬝ᵥ (((diagonal w * A + Aᵀ * diagonal w) ⊗ₖ Γ) *ᵥ ε) ≤ -(lam * (ε ⬝ᵥ ε)) := by
      rw [hneg, Matrix.neg_mulVec, dotProduct_neg]
      linarith
    refine h2.trans ?_
    set E : ℝ := ε ⬝ᵥ ε with hE
    have hEnn : 0 ≤ E := Finset.sum_nonneg fun p _ => mul_self_nonneg _
    have hVE : V t ≤ (W + 1) * E := by
      have : ∀ i, e t i ⬝ᵥ e t i ≤ E := by
        intro i
        rw [hεε]
        exact Finset.single_le_sum (f := fun i => e t i ⬝ᵥ e t i)
          (fun i _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (Finset.mem_univ i)
      calc V t ≤ ∑ i, w i * E := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (this i) (hwpos i).le
        _ = W * E := by rw [← Finset.sum_mul]
        _ ≤ (W + 1) * E := by nlinarith
    have : κ * V t ≤ lam * E := by
      have h3 : κ * (W + 1) = lam := by rw [hκdef]; field_simp
      calc κ * V t ≤ κ * ((W + 1) * E) := mul_le_mul_of_nonneg_left hVE hκ.le
        _ = lam * E := by rw [← h3]; ring
    linarith
  have hmono : ∀ t, 0 ≤ t → V t * Real.exp (κ * t) ≤ V 0 := by
    intro t ht
    set g : ℝ → ℝ := fun t => V t * Real.exp (κ * t) with hg
    have hcont : ContinuousOn g (Set.Ici 0) := by
      intro t ht
      obtain ⟨v, hv, _⟩ := hdiff t ht
      exact hv.continuousWithinAt.mul (by fun_prop : Continuous fun t : ℝ => Real.exp (κ * t)).continuousWithinAt
    have hder : ∀ t ∈ interior (Set.Ici (0:ℝ)), ∃ v, HasDerivAt g v t ∧ v ≤ 0 := by
      intro t ht
      rw [interior_Ici] at ht
      obtain ⟨v, hv, hvle⟩ := hdiff t (le_of_lt ht)
      have hv' : HasDerivAt V v t := hv.hasDerivAt (Ici_mem_nhds ht)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (κ * t)) (Real.exp (κ * t) * (κ * 1)) t :=
        ((hasDerivAt_id t).const_mul κ).exp
      refine ⟨_, hv'.mul h2, ?_⟩
      have := Real.exp_pos (κ * t)
      nlinarith
    have hanti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      · intro t ht
        obtain ⟨v, hv, _⟩ := hder t ht
        exact hv.differentiableAt.differentiableWithinAt
      · intro t ht
        obtain ⟨v, hv, hle⟩ := hder t ht
        rw [hv.deriv]; exact hle
    have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa [hg] using this
  have hbound : ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-(κ * t)) := by
    intro t ht
    have h1 := hmono t ht
    have h2 := Real.exp_pos (κ * t)
    have h3 : Real.exp (κ * t) * Real.exp (-(κ * t)) = 1 := by rw [← Real.exp_add]; simp
    have : V t = V t * Real.exp (κ * t) * Real.exp (-(κ * t)) := by
      rw [mul_assoc, h3, mul_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  intro i
  rw [tendsto_pi_nhds]
  intro a
  have hrhs : Tendsto (fun t : ℝ => Real.sqrt (V 0 / w i * Real.exp (-(κ * t)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => κ * t) atTop atTop := tendsto_id.const_mul_atTop hκ
    have h2 : Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := h2.const_mul (V 0 / w i)
    have h4 := (Real.continuous_sqrt.tendsto _).comp h3
    simpa [Function.comp_def] using h4
  refine squeeze_zero_norm' ?_ hrhs
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  have h1 : w i * (e t i a) ^ 2 ≤ V t := by
    have h2 : (e t i a) ^ 2 ≤ e t i ⬝ᵥ e t i := by
      rw [sq]
      exact Finset.single_le_sum (f := fun a => e t i a * e t i a) (fun a _ => mul_self_nonneg _) (Finset.mem_univ a)
    calc w i * (e t i a) ^ 2 ≤ w i * (e t i ⬝ᵥ e t i) := mul_le_mul_of_nonneg_left h2 (hwpos i).le
      _ ≤ V t := Finset.single_le_sum (f := fun i => w i * (e t i ⬝ᵥ e t i))
          (fun i _ => mul_nonneg (hwpos i).le (Finset.sum_nonneg fun a _ => mul_self_nonneg _)) (Finset.mem_univ i)
  have h3 := hbound t ht
  have hwi := hwpos i
  have : (x t i - s t) a = e t i a := rfl
  show ((x t i - s t) a) ^ 2 ≤ _
  rw [this, div_mul_eq_mul_div, le_div_iff₀ hwi]
  nlinarith
