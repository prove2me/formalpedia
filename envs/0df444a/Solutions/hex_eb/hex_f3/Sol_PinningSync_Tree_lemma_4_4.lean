-- Prove2me | solution 1 for PinningSync.Tree.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:47:25.064272+00:00
-- url     : https://prove2.me/submissions/f727f28f-7575-41dd-9c0a-099d6f5669c3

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

theorem solution {N M : ℕ} (blk : Fin N → Fin M) (Gbar : Matrix (Fin N) (Fin N) ℝ)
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
