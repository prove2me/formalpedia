-- Prove2me | solution 1 for NestedCollisionTS.theorem_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:38:16.976119+00:00
-- url     : https://prove2.me/submissions/dd86bf63-cead-4fc3-86a3-3d98bd5a62d8

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace T64

open Finset

/-- The indicator of a proposition, as a real number. -/
noncomputable def ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) [Decidable P] : 0 ≤ ind P := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (P : Prop) [Decidable P] : ind P ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_and (P Q : Prop) [Decidable P] [Decidable Q] : ind (P ∧ Q) = ind P * ind Q := by
  unfold ind; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma ind_pos {P : Prop} [Decidable P] (h : P) : ind P = 1 := if_pos h

lemma ind_neg {P : Prop} [Decidable P] (h : ¬ P) : ind P = 0 := if_neg h

lemma ind_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : ind P = ind Q := by
  unfold ind; by_cases hP : P
  · have hQ : Q := h.mp hP
    simp [hP, hQ]
  · have hQ : ¬ Q := fun hq => hP (h.mpr hq)
    simp [hP, hQ]

/-- Second moment of a sum of indicators with prescribed first and second moments. -/
theorem second_moment {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → Prop) [∀ i ω, Decidable (X i ω)] (q : ℝ)
    (h1 : ∀ i, ∑ ω, ind (X i ω) = q * Fintype.card Ω)
    (h2 : ∀ i j, i ≠ j → ∑ ω, ind (X i ω ∧ X j ω) = q ^ 2 * Fintype.card Ω) :
    ∑ ω, ((∑ i, ind (X i ω)) - Fintype.card ι * q) ^ 2
      = Fintype.card ι * q * (1 - q) * Fintype.card Ω := by
  have hZ : ∀ ω, (∑ i, ind (X i ω)) ^ 2 = ∑ i, ∑ j, ind (X i ω ∧ X j ω) := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
    simp_rw [ind_and]
  have hS1 : ∑ ω, ∑ i, ind (X i ω) = Fintype.card ι * q * Fintype.card Ω := by
    rw [Finset.sum_comm]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hS2 : ∑ ω, ∑ i, ∑ j, ind (X i ω ∧ X j ω) = ∑ i, ∑ j, ∑ ω, ind (X i ω ∧ X j ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hdiag : ∀ i, ∑ j, ∑ ω, ind (X i ω ∧ X j ω)
      = q * Fintype.card Ω + ((Fintype.card ι : ℝ) - 1) * (q ^ 2 * Fintype.card Ω) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hii : ∑ ω, ind (X i ω ∧ X i ω) = q * Fintype.card Ω := by
      rw [← h1 i]
      exact Finset.sum_congr rfl fun ω _ => ind_congr and_self_iff
    rw [hii]
    rw [Finset.sum_congr rfl (fun j hj => h2 i j (Finset.ne_of_mem_erase hj).symm)]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul]
    have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [Nat.cast_sub hpos]
    simp
  have hexp : ∀ ω, ((∑ i, ind (X i ω)) - Fintype.card ι * q) ^ 2
      = (∑ i, ind (X i ω)) ^ 2 - 2 * (Fintype.card ι * q) * (∑ i, ind (X i ω))
        + (Fintype.card ι * q) ^ 2 := by
    intro ω; ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp_rw [hZ]
  rw [hS2, hS1]
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Chebyshev: the mass of `Z < μ/2` times `(μ/2)²` is at most the second central moment. -/
theorem cheb_half {Ω : Type} [Fintype Ω] (Z : Ω → ℝ) (hZ0 : ∀ ω, 0 ≤ Z ω) (μ : ℝ)
    (hμ : 0 < μ) :
    ∑ ω, ind (Z ω < μ / 2) * (μ / 2) ^ 2 ≤ ∑ ω, (Z ω - μ) ^ 2 := by
  refine Finset.sum_le_sum fun ω _ => ?_
  unfold ind
  split_ifs with h
  · have h0 := hZ0 ω
    nlinarith
  · simp only [zero_mul]; positivity

/-- Translation invariance at one coordinate. -/
theorem sum_translate {β A : Type} [Fintype β] [DecidableEq β] [AddCommGroup A] [Fintype A]
    (f : (β → A) → ℝ) (b : β) :
    ∑ G, f G = (Fintype.card A : ℝ)⁻¹ * ∑ G, ∑ c : A, f (G + (Pi.single b c : β → A)) := by
  have h : ∀ c : A, ∑ G, f (G + (Pi.single b c : β → A)) = ∑ G, f G := fun c =>
    Fintype.sum_equiv (Equiv.addRight (Pi.single b c)) _ _ (fun G => rfl)
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card A : ℝ) ≠ 0 := by
    have := Fintype.card_pos (α := A)
    positivity
  field_simp

/-- If translating coordinate `b` hits `E1` for exactly one shift and leaves `E2` unchanged,
then `E1` is independent of `E2` with probability `1/|A|`. -/
theorem sum_ind_and_translate {β A : Type} [Fintype β] [DecidableEq β] [AddCommGroup A]
    [Fintype A] (E1 E2 : (β → A) → Prop) [DecidablePred E1] [DecidablePred E2] (b : β)
    (h1 : ∀ G, (Finset.univ.filter (fun c : A => E1 (G + (Pi.single b c : β → A)))).card = 1)
    (h2 : ∀ G (c : A), E2 (G + (Pi.single b c : β → A)) ↔ E2 G) :
    ∑ G, ind (E1 G ∧ E2 G) = (Fintype.card A : ℝ)⁻¹ * ∑ G, ind (E2 G) := by
  rw [sum_translate (fun G => ind (E1 G ∧ E2 G)) b]
  congr 1
  refine Finset.sum_congr rfl fun G _ => ?_
  simp_rw [ind_and]
  have hE2 : ∀ c, ind (E2 (G + (Pi.single b c : β → A))) = ind (E2 G) := fun c => ind_congr (h2 G c)
  simp_rw [hE2, ← Finset.sum_mul]
  have hs : ∑ c : A, ind (E1 (G + (Pi.single b c : β → A))) = 1 := by
    unfold ind
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, h1 G]
    simp
  rw [hs, one_mul]


/-- Tail bound from the second moment: `Pr[Z < μ/2] ≤ 4/μ`. -/
theorem tail_bound {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (X : ι → Ω → Prop) [∀ i ω, Decidable (X i ω)] (q : ℝ) (hq0 : 0 ≤ q)
    (h1 : ∀ i, ∑ ω, ind (X i ω) = q * Fintype.card Ω)
    (h2 : ∀ i j, i ≠ j → ∑ ω, ind (X i ω ∧ X j ω) = q ^ 2 * Fintype.card Ω)
    (hμ : 0 < (Fintype.card ι : ℝ) * q) :
    ∑ ω, ind ((∑ i, ind (X i ω)) < Fintype.card ι * q / 2)
      ≤ 4 / ((Fintype.card ι : ℝ) * q) * Fintype.card Ω := by
  set μ : ℝ := (Fintype.card ι : ℝ) * q with hμdef
  have hc := cheb_half (fun ω => ∑ i, ind (X i ω))
    (fun ω => Finset.sum_nonneg fun i _ => ind_nonneg _) μ hμ
  rw [second_moment X q h1 h2, ← Finset.sum_mul] at hc
  have hΩ : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  have hS0 : 0 ≤ ∑ ω, ind ((∑ i, ind (X i ω)) < μ / 2) :=
    Finset.sum_nonneg fun ω _ => ind_nonneg _
  have key : (∑ ω, ind ((∑ i, ind (X i ω)) < μ / 2)) * μ ≤ 4 * Fintype.card Ω := by
    have h' : (∑ ω, ind ((∑ i, ind (X i ω)) < μ / 2)) * (μ / 2) ^ 2 ≤ μ * Fintype.card Ω := by
      calc _ ≤ μ * (1 - q) * Fintype.card Ω := hc
        _ ≤ μ * Fintype.card Ω := by
          have := mul_nonneg (mul_nonneg hμ.le hq0) hΩ
          nlinarith
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
  linarith

lemma sum_ind_eq_card {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] :
    ∑ i, ind (P i) = ((Finset.univ.filter P).card : ℝ) := by
  unfold ind
  rw [Finset.sum_boole]

/-- The equation `S + c = y` has exactly one solution `c`. -/
lemma card_filter_add_eq {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (S y : A) :
    (Finset.univ.filter (fun c : A => S + c = y)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨y - S, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [h]; abel

/-! ### Block embedding of offset tuples -/

lemma block_inj {m : ℕ} {i i' a a' : ℕ} (ha : a < m) (ha' : a' < m)
    (h : i * m + a = i' * m + a') : i = i' ∧ a = a' := by
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exfalso
    have : (i + 1) * m ≤ i' * m := Nat.mul_le_mul_right m hlt
    nlinarith
  · subst heq; omega
  · exfalso
    have : (i' + 1) * m ≤ i * m := Nat.mul_le_mul_right m hgt
    nlinarith

/-- The point of block `i` with offset `o i`. -/
def emb {l m M : ℕ} (hT : l * m ≤ M) (o : Fin l → Fin m) (i : Fin l) : Fin M :=
  ⟨i.val * m + (o i).val, by
    have h1 : (o i).val < m := (o i).isLt
    have h2 : i.val + 1 ≤ l := i.isLt
    calc i.val * m + (o i).val < i.val * m + m := Nat.add_lt_add_left h1 _
      _ = (i.val + 1) * m := by ring
      _ ≤ l * m := Nat.mul_le_mul_right m h2
      _ ≤ M := hT⟩

lemma emb_eq_iff {l m M : ℕ} (hT : l * m ≤ M) (o o' : Fin l → Fin m) (i i' : Fin l) :
    emb hT o i = emb hT o' i' ↔ i = i' ∧ o i = o' i' := by
  constructor
  · intro h
    have h' : i.val * m + (o i).val = i'.val * m + (o' i').val := congrArg Fin.val h
    obtain ⟨h1, h2⟩ := block_inj (o i).isLt (o' i').isLt h'
    exact ⟨Fin.ext h1, Fin.ext h2⟩
  · rintro ⟨rfl, h⟩
    apply Fin.ext
    show i.val * m + (o i).val = i.val * m + (o' i).val
    rw [h]

lemma emb_strictMono {l m M : ℕ} (hT : l * m ≤ M) (o : Fin l → Fin m) :
    StrictMono (emb hT o) := by
  intro i i' hii
  rw [Fin.lt_def] at hii ⊢
  show i.val * m + (o i).val < i'.val * m + (o i').val
  have h1 : (o i).val < m := (o i).isLt
  have : (i.val + 1) * m ≤ i'.val * m := Nat.mul_le_mul_right m hii
  nlinarith

/-! ### Pairwise independence for the `H`-phase -/

section HPhase

variable {l m M N : ℕ} [NeZero N] (hT : l * m ≤ M) (y : Fin N)

/-- Offset tuple `o` has `H`-sum `y`. -/
def XH (o : Fin l → Fin m) (H : Fin M → Fin N) : Prop := ∑ i, H (emb hT o i) = y

instance (o : Fin l → Fin m) (H : Fin M → Fin N) : Decidable (XH hT y o H) := by
  unfold XH; infer_instance

lemma sum_shift_mem (o : Fin l → Fin m) (i0 : Fin l) (H : Fin M → Fin N) (c : Fin N) :
    ∑ i, (H + (Pi.single (emb hT o i0) c : Fin M → Fin N)) (emb hT o i) =
      ∑ i, H (emb hT o i) + c := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  congr 1
  have : ∀ i, (if emb hT o i = emb hT o i0 then c else 0) = (if i = i0 then c else 0) := by
    intro i
    apply if_congr _ rfl rfl
    rw [emb_eq_iff]
    constructor
    · exact fun h => h.1
    · intro h; subst h; exact ⟨rfl, rfl⟩
  simp_rw [this]
  simp

lemma sum_shift_nmem (o' : Fin l → Fin m) (b : Fin M) (hb : ∀ i, emb hT o' i ≠ b)
    (H : Fin M → Fin N) (c : Fin N) :
    ∑ i, (H + (Pi.single b c : Fin M → Fin N)) (emb hT o' i) = ∑ i, H (emb hT o' i) := by
  simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
  have : ∀ i, (if emb hT o' i = b then c else 0) = 0 := fun i => if_neg (hb i)
  simp_rw [this]
  simp

lemma XH_first (hl : 1 ≤ l) (o : Fin l → Fin m) :
    ∑ H, ind (XH hT y o H) = (1 / (N : ℝ)) * Fintype.card (Fin M → Fin N) := by
  have i0 : Fin l := ⟨0, hl⟩
  have h := sum_ind_and_translate (fun H => XH hT y o H) (fun _ => True) (emb hT o i0)
    (fun H => by
      have : ∀ c, XH hT y o (H + (Pi.single (emb hT o i0) c : Fin M → Fin N)) ↔
          ∑ i, H (emb hT o i) + c = y := by
        intro c; unfold XH; rw [sum_shift_mem]
      simp_rw [this]
      exact card_filter_add_eq _ _)
    (fun H c => Iff.rfl)
  have e1 : ∀ H, ind (XH hT y o H ∧ True) = ind (XH hT y o H) := fun H => ind_congr ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  simp_rw [e1] at h
  rw [h]
  unfold ind
  simp [Fintype.card_fin]

lemma XH_pair (hl : 1 ≤ l) (o o' : Fin l → Fin m) (hne : o ≠ o') :
    ∑ H, ind (XH hT y o H ∧ XH hT y o' H) =
      (1 / (N : ℝ)) ^ 2 * Fintype.card (Fin M → Fin N) := by
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  have hb : ∀ i, emb hT o' i ≠ emb hT o i0 := by
    intro i h
    rw [emb_eq_iff] at h
    obtain ⟨rfl, h2⟩ := h
    exact hi0 h2.symm
  have h := sum_ind_and_translate (fun H => XH hT y o H) (fun H => XH hT y o' H) (emb hT o i0)
    (fun H => by
      have : ∀ c, XH hT y o (H + (Pi.single (emb hT o i0) c : Fin M → Fin N)) ↔
          ∑ i, H (emb hT o i) + c = y := by
        intro c; unfold XH; rw [sum_shift_mem]
      simp_rw [this]
      exact card_filter_add_eq _ _)
    (fun H c => by
      show (∑ i, (H + (Pi.single (emb hT o i0) c : Fin M → Fin N)) (emb hT o' i) = y) ↔
        ∑ i, H (emb hT o' i) = y
      rw [sum_shift_nmem hT o' _ hb])
  rw [h, XH_first hT y hl o', Fintype.card_fin]
  ring

lemma H_tail (hl : 1 ≤ l) (hμ : 0 < (m : ℝ) ^ l / N) :
    ∑ H : Fin M → Fin N, ind ((∑ o : Fin l → Fin m, ind (XH hT y o H)) < (m : ℝ) ^ l / N / 2)
      ≤ 4 / ((m : ℝ) ^ l / N) * Fintype.card (Fin M → Fin N) := by
  have hcard : ((Fintype.card (Fin l → Fin m) : ℕ) : ℝ) * (1 / (N : ℝ)) = (m : ℝ) ^ l / N := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]; ring
  have h := tail_bound (fun o H => XH hT y o H) (1 / (N : ℝ)) (by positivity)
    (fun o => XH_first hT y hl o) (fun o o' hne => XH_pair hT y hl o o' hne)
    (by rw [hcard]; exact hμ)
  rw [hcard] at h
  exact h

end HPhase

/-! ### Pairwise independence for the `G`-phase -/

lemma shift_apply {β A : Type} [DecidableEq β] [AddCommGroup A] (G : β → A) (b : β) (c : A)
    (x : β) : (G + (Pi.single b c : β → A)) x = G x + if x = b then c else 0 := by
  simp [Pi.single_apply]

section GPhase

variable {β : Type} [Fintype β] [DecidableEq β] {N0 : ℕ} [NeZero N0] {r : ℕ}
  (aA aB : Fin r → β)

/-- The pair `(i, j)` of group-`A` and group-`B` addresses collides under `G`. -/
def XG (p : Fin r × Fin r) (G : β → Fin N0) : Prop := G (aA p.1) = G (aB p.2)

instance (p : Fin r × Fin r) (G : β → Fin N0) : Decidable (XG aA aB p G) := by
  unfold XG; infer_instance

variable {aA aB}

lemma XG_first (hAB : ∀ i j, aA i ≠ aB j) (p : Fin r × Fin r) :
    ∑ G : β → Fin N0, ind (XG aA aB p G) = (1 / (N0 : ℝ)) * Fintype.card (β → Fin N0) := by
  have h := sum_ind_and_translate (fun G : β → Fin N0 => XG aA aB p G) (fun _ => True) (aA p.1)
    (fun G => by
      have : ∀ c, XG aA aB p (G + (Pi.single (aA p.1) c : β → Fin N0)) ↔
          G (aA p.1) + c = G (aB p.2) := by
        intro c
        simp only [XG, shift_apply, ↓reduceIte, if_neg (hAB p.1 p.2).symm, add_zero]
      simp_rw [this]
      exact card_filter_add_eq _ _)
    (fun G c => Iff.rfl)
  have e1 : ∀ G : β → Fin N0, ind (XG aA aB p G ∧ True) = ind (XG aA aB p G) := fun G =>
    ind_congr ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  simp_rw [e1] at h
  rw [h]
  unfold ind
  simp [Fintype.card_fin]

lemma XG_pair (hA : Function.Injective aA) (hB : Function.Injective aB)
    (hAB : ∀ i j, aA i ≠ aB j) (p p' : Fin r × Fin r) (hne : p ≠ p') :
    ∑ G : β → Fin N0, ind (XG aA aB p G ∧ XG aA aB p' G) =
      (1 / (N0 : ℝ)) ^ 2 * Fintype.card (β → Fin N0) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  by_cases hii : i = i'
  · subst hii
    have hjj : j ≠ j' := fun h => hne (by rw [h])
    have h := sum_ind_and_translate (fun G => XG aA aB (i, j) G) (fun G => XG aA aB (i, j') G)
      (aB j)
      (fun G => by
        have : ∀ c, XG aA aB (i, j) (G + (Pi.single (aB j) c : β → Fin N0)) ↔
            G (aB j) + c = G (aA i) := by
          intro c
          simp only [XG, shift_apply, ↓reduceIte, if_neg (hAB i j), add_zero]
          exact eq_comm
        simp_rw [this]
        exact card_filter_add_eq _ _)
      (fun G c => by
        have hb : aB j' ≠ aB j := fun h => hjj (hB h).symm
        simp only [XG, shift_apply, if_neg (hAB i j), if_neg hb, add_zero])
    rw [h, XG_first hAB (i, j'), Fintype.card_fin]
    ring
  · have h := sum_ind_and_translate (fun G => XG aA aB (i, j) G) (fun G => XG aA aB (i', j') G)
      (aA i)
      (fun G => by
        have : ∀ c, XG aA aB (i, j) (G + (Pi.single (aA i) c : β → Fin N0)) ↔
            G (aA i) + c = G (aB j) := by
          intro c
          simp only [XG, shift_apply, ↓reduceIte, if_neg (hAB i j).symm, add_zero]
        simp_rw [this]
        exact card_filter_add_eq _ _)
      (fun G c => by
        have ha : aA i' ≠ aA i := fun h => hii (hA h).symm
        simp only [XG, shift_apply, if_neg ha, if_neg (hAB i j').symm, add_zero])
    rw [h, XG_first hAB (i', j'), Fintype.card_fin]
    ring

lemma G_tail (hA : Function.Injective aA) (hB : Function.Injective aB)
    (hAB : ∀ i j, aA i ≠ aB j) (hμ : 0 < (r : ℝ) ^ 2 / N0) :
    ∑ G : β → Fin N0, ind ((∑ p : Fin r × Fin r, ind (XG aA aB p G)) < (r : ℝ) ^ 2 / N0 / 2)
      ≤ 4 / ((r : ℝ) ^ 2 / N0) * Fintype.card (β → Fin N0) := by
  have hcard : ((Fintype.card (Fin r × Fin r) : ℕ) : ℝ) * (1 / (N0 : ℝ)) = (r : ℝ) ^ 2 / N0 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have h := tail_bound (fun p G => XG aA aB p G) (1 / (N0 : ℝ)) (by positivity)
    (fun p => XG_first hAB p) (fun p p' hne => XG_pair hA hB hAB p p' hne)
    (by rw [hcard]; exact hμ)
  rw [hcard] at h
  exact h

end GPhase


/-! ### Deterministic runs of classical programs -/

section Det

variable {σ : Type} {M N l N0 : ℕ}

/-- The deterministic transition of a query step. -/
def detStep (H : Fin M → Fin N) (G : Tup M l → Fin N0) : CStep σ M N l N0 → σ → σ
  | .rand _, s => s
  | .qH addr upd, s => upd s (H (addr s))
  | .qG addr upd, s => upd s (G (addr s))

/-- The deterministic run of a program of query steps. -/
def detRun (H : Fin M → Fin N) (G : Tup M l → Fin N0) (prog : List (CStep σ M N l N0))
    (s : σ) : σ :=
  prog.foldl (fun s st => detStep H G st s) s

variable [Fintype σ] [DecidableEq σ]

lemma act_dirac (H : Fin M → Fin N) (G : Tup M l → Fin N0) (st : CStep σ M N l N0)
    (hst : st.isQuery = true) (s : σ) :
    st.act H G (fun s' => if s' = s then 1 else 0) =
      fun s' => if s' = detStep H G st s then 1 else 0 := by
  cases st with
  | rand K => simp [CStep.isQuery] at hst
  | qH addr upd =>
    funext s'
    show (∑ b, if upd b (H (addr b)) = s' then (if b = s then (1:ℝ) else 0) else 0) =
      if s' = upd s (H (addr s)) then 1 else 0
    rw [Finset.sum_eq_single s]
    · by_cases h : upd s (H (addr s)) = s'
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    · intro b _ hb; split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ s) h
  | qG addr upd =>
    funext s'
    show (∑ b, if upd b (G (addr b)) = s' then (if b = s then (1:ℝ) else 0) else 0) =
      if s' = upd s (G (addr s)) then 1 else 0
    rw [Finset.sum_eq_single s]
    · by_cases h : upd s (G (addr s)) = s'
      · rw [if_pos h, if_pos rfl, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    · intro b _ hb; split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ s) h

lemma cRun_dirac (H : Fin M → Fin N) (G : Tup M l → Fin N0) (prog : List (CStep σ M N l N0))
    (hq : ∀ st ∈ prog, st.isQuery = true) (s : σ) :
    cRun H G prog (fun s' => if s' = s then 1 else 0) =
      fun s' => if s' = detRun H G prog s then 1 else 0 := by
  induction prog generalizing s with
  | nil => rfl
  | cons st rest ih =>
    have h1 : st.isQuery = true := hq st (List.mem_cons_self ..)
    have h2 : ∀ st' ∈ rest, st'.isQuery = true := fun st' h => hq st' (List.mem_cons_of_mem _ h)
    show List.foldl (fun e s => s.act H G e) (st.act H G (fun s' => if s' = s then 1 else 0)) rest
      = fun s' => if s' = List.foldl (fun s st => detStep H G st s) (detStep H G st s) rest then 1
        else 0
    rw [act_dirac H G st h1 s]
    exact ih h2 _

end Det

/-! ### The algorithm -/

def idxA {r : ℕ} (i : Fin r) : Fin (2 * r) := ⟨i.val, by omega⟩

def idxB {r : ℕ} (j : Fin r) : Fin (2 * r) := ⟨r + j.val, by omega⟩

section Alg

variable {l m M N N0 : ℕ} [NeZero N] (hT : l * m ≤ M) (y : Fin N) (r : ℕ) (d0 : Tup M l)

/-- Offset tuples whose (recorded) `H`-sum is `y`. -/
noncomputable def found (h : Fin M → Fin N) : Finset (Fin l → Fin m) :=
  Finset.univ.filter (fun o => ∑ i, h (emb hT o i) = y)

/-- The candidate tuples, in a fixed order. -/
noncomputable def cand (h : Fin M → Fin N) : List (Tup M l) :=
  (found hT y h).toList.map (fun o => emb hT o)

/-- The `j`-th candidate tuple (or `d0`). -/
noncomputable def addrG (h : Fin M → Fin N) (j : ℕ) : Tup M l := (cand hT y h).getD j d0

/-- The state: recorded `H`-values and the `2r` queried `G`-addresses with their answers. -/
abbrev St (M N N0 l r : ℕ) := (Fin M → Fin N) × (Fin (2 * r) → Tup M l × Fin N0)

def stepH (a : Fin M) : CStep (St M N N0 l r) M N l N0 :=
  .qH (fun _ => a) (fun s v => (Function.update s.1 a v, s.2))

noncomputable def stepG (j : Fin (2 * r)) : CStep (St M N N0 l r) M N l N0 :=
  .qG (fun s => addrG hT y d0 s.1 j) (fun s v => (s.1, Function.update s.2 j (addrG hT y d0 s.1 j, v)))

def ptsH : List (Fin M) := (List.finRange (l * m)).map (Fin.castLE hT)

noncomputable def progA : List (CStep (St M N N0 l r) M N l N0) :=
  (ptsH hT).map (stepH r) ++ (List.finRange (2 * r)).map (stepG hT y r d0)

/-- The output: a colliding pair (group `A` against group `B`) among the recorded answers. -/
noncomputable def outA (s : St M N N0 l r) : Tup M l × Tup M l := by
  classical
  exact if h : ∃ p : Fin r × Fin r, (s.2 (idxA p.1)).2 = (s.2 (idxB p.2)).2 then
    ((s.2 (idxA h.choose.1)).1, (s.2 (idxB h.choose.2)).1)
  else (d0, d0)

lemma progA_query (st : CStep (St M N N0 l r) M N l N0) (h : st ∈ progA (N0 := N0) hT y r d0) :
    st.isQuery = true := by
  unfold progA at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
    rfl
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    rfl

lemma detRun_H (H : Fin M → Fin N) (G : Tup M l → Fin N0) (ps : List (Fin M))
    (s : St M N N0 l r) :
    detRun H G (ps.map (stepH r)) s = (fun a => if a ∈ ps then H a else s.1 a, s.2) := by
  induction ps generalizing s with
  | nil => simp [detRun]
  | cons a0 ps ih =>
    show detRun H G (ps.map (stepH r)) (detStep H G (stepH r a0) s) = _
    rw [ih]
    simp only [detStep, stepH]
    refine Prod.ext ?_ rfl
    funext a
    simp only [List.mem_cons]
    by_cases ha : a ∈ ps
    · simp [ha]
    · by_cases ha0 : a = a0
      · subst ha0; simp [ha]
      · simp [ha, ha0, Function.update_of_ne ha0]

lemma detRun_G (H : Fin M → Fin N) (G : Tup M l → Fin N0) (js : List (Fin (2 * r)))
    (s : St M N N0 l r) :
    detRun H G (js.map (stepG hT y r d0)) s =
      (s.1, fun j => if j ∈ js then (addrG hT y d0 s.1 j, G (addrG hT y d0 s.1 j)) else s.2 j) := by
  induction js generalizing s with
  | nil => simp [detRun]
  | cons j0 js ih =>
    show detRun H G (js.map (stepG hT y r d0)) (detStep H G (stepG hT y r d0 j0) s) = _
    rw [ih]
    simp only [detStep, stepG]
    refine Prod.ext rfl ?_
    funext j
    simp only [List.mem_cons]
    by_cases hj : j ∈ js
    · simp [hj]
    · by_cases hj0 : j = j0
      · subst hj0; simp [hj]
      · simp [hj, hj0, Function.update_of_ne hj0]

/-- The recorded `H`-values after the `H`-phase. -/
def finalH (H : Fin M → Fin N) : Fin M → Fin N := fun a => if a ∈ ptsH hT then H a else 0

/-- The initial state. -/
def s0 [NeZero N0] : St M N N0 l r := (fun _ => 0, fun _ => (d0, 0))

lemma emb_mem_ptsH (o : Fin l → Fin m) (i : Fin l) : emb hT o i ∈ ptsH hT := by
  unfold ptsH
  rw [List.mem_map]
  have hlt : i.val * m + (o i).val < l * m := by
    have h1 : (o i).val < m := (o i).isLt
    have h2 : i.val + 1 ≤ l := i.isLt
    calc i.val * m + (o i).val < i.val * m + m := Nat.add_lt_add_left h1 _
      _ = (i.val + 1) * m := by ring
      _ ≤ l * m := Nat.mul_le_mul_right m h2
  exact ⟨⟨i.val * m + (o i).val, hlt⟩, List.mem_finRange _, rfl⟩

lemma found_finalH (H : Fin M → Fin N) : found hT y (finalH hT H) = found hT y H := by
  unfold found
  refine Finset.filter_congr fun o _ => ?_
  have : ∀ i, finalH hT H (emb hT o i) = H (emb hT o i) := fun i => by
    unfold finalH; rw [if_pos (emb_mem_ptsH hT o i)]
  simp_rw [this]

lemma addrG_finalH (H : Fin M → Fin N) : addrG hT y d0 (finalH hT H) = addrG hT y d0 H := by
  unfold addrG cand; rw [found_finalH]

lemma final_eq [NeZero N0] (H : Fin M → Fin N) (G : Tup M l → Fin N0) :
    detRun H G (progA hT y r d0) (s0 r d0) =
      (finalH hT H, fun j : Fin (2 * r) => (addrG hT y d0 H j, G (addrG hT y d0 H j))) := by
  unfold progA detRun
  rw [List.foldl_append]
  have h1 := detRun_H (N0 := N0) r H G (ptsH hT) (s0 r d0)
  unfold detRun at h1
  rw [h1]
  have h2 := detRun_G hT y r d0 H G (List.finRange (2 * r))
    (fun a => if a ∈ ptsH hT then H a else (s0 (N := N) (N0 := N0) r d0).1 a, (s0 (N := N) (N0 := N0) r d0).2)
  unfold detRun at h2
  rw [h2]
  have hf : (fun a => if a ∈ ptsH hT then H a else (s0 (N := N) (N0 := N0) r d0).1 a) = finalH hT H := by
    funext a; rfl
  rw [hf, addrG_finalH]
  refine Prod.ext rfl ?_
  funext j
  simp [List.mem_finRange]

lemma cand_mem (H : Fin M → Fin N) (x : Tup M l) (hx : x ∈ cand hT y H) :
    IsValid x ∧ tupleSum H x = y := by
  unfold cand at hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
  rw [Finset.mem_toList] at ho
  unfold found at ho
  rw [Finset.mem_filter] at ho
  exact ⟨emb_strictMono hT o, ho.2⟩

lemma emb_injective : Function.Injective (fun o : Fin l → Fin m => emb hT o) := by
  intro o o' h
  funext i
  have := congrFun h i
  exact ((emb_eq_iff hT o o' i i).mp this).2

lemma cand_nodup (H : Fin M → Fin N) : (cand hT y H).Nodup :=
  (Finset.nodup_toList _).map (emb_injective hT)

lemma cand_length (H : Fin M → Fin N) : (cand hT y H).length = (found hT y H).card := by
  unfold cand; rw [List.length_map, Finset.length_toList]

lemma addrG_mem (H : Fin M → Fin N) (j : ℕ) (hj : j < (cand hT y H).length) :
    addrG hT y d0 H j ∈ cand hT y H := by
  unfold addrG
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

lemma addrG_ne (H : Fin M → Fin N) (j j' : ℕ) (hj : j < (cand hT y H).length)
    (hj' : j' < (cand hT y H).length) (hne : j ≠ j') :
    addrG hT y d0 H j ≠ addrG hT y d0 H j' := by
  unfold addrG
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  intro h
  exact hne ((cand_nodup hT y H).getElem_inj_iff.mp h)

/-- Enough candidates and a collision between the two groups give a solution. -/
lemma sol_of_good [NeZero N0] (H : Fin M → Fin N) (G : Tup M l → Fin N0)
    (hgood : 2 * r ≤ (cand hT y H).length)
    (hcoll : ∃ p : Fin r × Fin r, G (addrG hT y d0 H (idxA p.1)) = G (addrG hT y d0 H (idxB p.2))) :
    IsNestedSolution H G y (outA r d0 (detRun H G (progA hT y r d0) (s0 r d0))) := by
  rw [final_eq]
  have hc : ∃ p : Fin r × Fin r,
      ((fun j : Fin (2 * r) => (addrG hT y d0 H j, G (addrG hT y d0 H j))) (idxA p.1)).2 =
      ((fun j : Fin (2 * r) => (addrG hT y d0 H j, G (addrG hT y d0 H j))) (idxB p.2)).2 := hcoll
  unfold outA
  rw [dif_pos hc]
  set q := hc.choose with hq
  have hqspec := hc.choose_spec
  rw [← hq] at hqspec
  simp only at hqspec ⊢
  have hA : (idxA q.1 : ℕ) < (cand hT y H).length := by
    show q.1.val < _; have := q.1.isLt; omega
  have hB : (idxB q.2 : ℕ) < (cand hT y H).length := by
    show r + q.2.val < _; have := q.2.isLt; omega
  have m1 := cand_mem hT y H _ (addrG_mem hT y d0 H _ hA)
  have m2 := cand_mem hT y H _ (addrG_mem hT y d0 H _ hB)
  refine ⟨m1.1, m2.1, ?_, m1.2, m2.2, hqspec⟩
  apply addrG_ne hT y d0 H _ _ hA hB
  show q.1.val ≠ r + q.2.val
  have := q.1.isLt
  omega

end Alg




/-! ### Success probability for a fixed target -/

lemma ind_exists_ge {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P] (μ : ℝ)
    (hμ : 0 < μ) : 1 - ind ((∑ i, ind (P i)) < μ / 2) ≤ ind (∃ i, P i) := by
  by_cases h : (∑ i, ind (P i)) < μ / 2
  · rw [ind_pos h]; linarith [ind_nonneg (∃ i, P i)]
  · have hex : ∃ i, P i := by
      by_contra hne
      have hne' : ∀ i, ¬ P i := fun i hi => hne ⟨i, hi⟩
      have : ∑ i, ind (P i) = 0 := Finset.sum_eq_zero fun i _ => ind_neg (hne' i)
      rw [this] at h
      exact h (by linarith)
    rw [ind_neg h, ind_pos hex]; norm_num

section Prob

variable {l m M N N0 : ℕ} [NeZero N] [NeZero N0] (hT : l * m ≤ M) (y : Fin N) (r : ℕ)
  (d0 : Tup M l)

lemma integrand_eq (H : Fin M → Fin N) (G : Tup M l → Fin N0) :
    (∑ s, if IsNestedSolution H G y (outA r d0 s) then
        cRun H G (progA hT y r d0) (fun s' => if s' = s0 r d0 then 1 else 0) s else 0)
      = ind (IsNestedSolution H G y (outA r d0 (detRun H G (progA hT y r d0) (s0 r d0)))) := by
  rw [cRun_dirac H G _ (progA_query hT y r d0) (s0 r d0)]
  rw [Finset.sum_eq_single (detRun H G (progA hT y r d0) (s0 r d0))]
  · unfold ind; simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma G_good (H : Fin M → Fin N) (hgood : 2 * r ≤ (cand hT y H).length)
    (hμG : 16 ≤ (r : ℝ) ^ 2 / N0) :
    (3 / 4 : ℝ) * Fintype.card (Tup M l → Fin N0) ≤
      ∑ G : Tup M l → Fin N0, ind (∃ p : Fin r × Fin r,
        G (addrG hT y d0 H (idxA p.1)) = G (addrG hT y d0 H (idxB p.2))) := by
  set aA : Fin r → Tup M l := fun i => addrG hT y d0 H (idxA i) with haA
  set aB : Fin r → Tup M l := fun j => addrG hT y d0 H (idxB j) with haB
  have hlenA : ∀ i : Fin r, (idxA i : ℕ) < (cand hT y H).length := fun i => by
    show i.val < _; have := i.isLt; omega
  have hlenB : ∀ j : Fin r, (idxB j : ℕ) < (cand hT y H).length := fun j => by
    show r + j.val < _; have := j.isLt; omega
  have hA : Function.Injective aA := by
    intro i i' h
    by_contra hne
    exact addrG_ne hT y d0 H _ _ (hlenA i) (hlenA i')
      (by show i.val ≠ i'.val; exact fun h' => hne (Fin.ext h')) h
  have hB : Function.Injective aB := by
    intro j j' h
    by_contra hne
    exact addrG_ne hT y d0 H _ _ (hlenB j) (hlenB j')
      (by show r + j.val ≠ r + j'.val; exact fun h' => hne (Fin.ext (by omega))) h
  have hAB : ∀ i j, aA i ≠ aB j := by
    intro i j
    exact addrG_ne hT y d0 H _ _ (hlenA i) (hlenB j)
      (by show i.val ≠ r + j.val; have := i.isLt; omega)
  have hμ : 0 < (r : ℝ) ^ 2 / N0 := by linarith
  have ht := G_tail (N0 := N0) hA hB hAB hμ
  have hpt : ∀ G : Tup M l → Fin N0,
      1 - ind ((∑ p : Fin r × Fin r, ind (XG aA aB p G)) < (r : ℝ) ^ 2 / N0 / 2) ≤
      ind (∃ p : Fin r × Fin r, G (addrG hT y d0 H (idxA p.1)) = G (addrG hT y d0 H (idxB p.2))) :=
    fun G => ind_exists_ge (fun p => XG aA aB p G) _ hμ
  have hsum := Finset.sum_le_sum fun G (_ : G ∈ Finset.univ) => hpt G
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  have h4 : 4 / ((r : ℝ) ^ 2 / N0) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hμ (by norm_num)]; linarith
  have hΩ : (0 : ℝ) ≤ Fintype.card (Tup M l → Fin N0) := Nat.cast_nonneg _
  nlinarith

lemma H_good (hl : 1 ≤ l) (hμH : 40 ≤ (m : ℝ) ^ l / N)
    (hrH : 2 * (r : ℝ) ≤ (m : ℝ) ^ l / N / 2) :
    (9 / 10 : ℝ) * Fintype.card (Fin M → Fin N) ≤
      ∑ H : Fin M → Fin N, ind (2 * r ≤ (cand hT y H).length) := by
  have hμ : 0 < (m : ℝ) ^ l / N := by linarith
  have ht := H_tail hT y hl hμ
  have hpt : ∀ H : Fin M → Fin N,
      1 - ind ((∑ o : Fin l → Fin m, ind (XH hT y o H)) < (m : ℝ) ^ l / N / 2) ≤
      ind (2 * r ≤ (cand hT y H).length) := by
    intro H
    by_cases h : (∑ o : Fin l → Fin m, ind (XH hT y o H)) < (m : ℝ) ^ l / N / 2
    · rw [ind_pos h]; linarith [ind_nonneg (2 * r ≤ (cand hT y H).length)]
    · have hZ : (∑ o : Fin l → Fin m, ind (XH hT y o H)) = ((cand hT y H).length : ℝ) := by
        rw [sum_ind_eq_card, cand_length]
        rfl
      have h' := h
      rw [hZ] at h'
      have hle : 2 * r ≤ (cand hT y H).length := by
        have : (2 * r : ℝ) ≤ (cand hT y H).length := by
          have := not_lt.mp h'
          linarith
        exact_mod_cast this
      rw [ind_neg h, ind_pos hle]; norm_num
  have hsum := Finset.sum_le_sum fun H (_ : H ∈ Finset.univ) => hpt H
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  have h4 : 4 / ((m : ℝ) ^ l / N) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hμ (by norm_num)]; linarith
  have hΩ : (0 : ℝ) ≤ Fintype.card (Fin M → Fin N) := Nat.cast_nonneg _
  nlinarith

theorem succ_y (hl : 1 ≤ l) (hμH : 40 ≤ (m : ℝ) ^ l / N)
    (hrH : 2 * (r : ℝ) ≤ (m : ℝ) ^ l / N / 2) (hμG : 16 ≤ (r : ℝ) ^ 2 / N0) :
    1 / 2 ≤ avg (fun HG : (Fin M → Fin N) × (Tup M l → Fin N0) =>
      ∑ s, if IsNestedSolution HG.1 HG.2 y (outA r d0 s) then
        cRun HG.1 HG.2 (progA hT y r d0) (fun s' => if s' = s0 r d0 then 1 else 0) s else 0) := by
  have e : ∀ HG : (Fin M → Fin N) × (Tup M l → Fin N0),
      (∑ s, if IsNestedSolution HG.1 HG.2 y (outA r d0 s) then
        cRun HG.1 HG.2 (progA hT y r d0) (fun s' => if s' = s0 r d0 then 1 else 0) s else 0) =
      ind (IsNestedSolution HG.1 HG.2 y
        (outA r d0 (detRun HG.1 HG.2 (progA hT y r d0) (s0 r d0)))) :=
    fun HG => integrand_eq hT y r d0 HG.1 HG.2
  unfold avg
  simp_rw [e]
  rw [Fintype.card_prod, Fintype.sum_prod_type]
  set ΩH : ℝ := (Fintype.card (Fin M → Fin N) : ℝ)
  set ΩG : ℝ := (Fintype.card (Tup M l → Fin N0) : ℝ)
  have hΩH : 0 < ΩH := by have := Fintype.card_pos (α := Fin M → Fin N); positivity
  have hΩG : 0 < ΩG := by have := Fintype.card_pos (α := Tup M l → Fin N0); positivity
  -- pointwise lower bound
  have hpt : ∀ H : Fin M → Fin N,
      ind (2 * r ≤ (cand hT y H).length) * ((3 / 4 : ℝ) * ΩG) ≤
        ∑ G : Tup M l → Fin N0, ind (IsNestedSolution H G y
          (outA r d0 (detRun H G (progA hT y r d0) (s0 r d0)))) := by
    intro H
    by_cases hg : 2 * r ≤ (cand hT y H).length
    · rw [show ind (2 * r ≤ (cand hT y H).length) = 1 from if_pos hg, one_mul]
      refine le_trans (G_good hT y r d0 H hg hμG) (Finset.sum_le_sum fun G _ => ?_)
      unfold ind
      split_ifs with h1 h2
      · exact le_refl _
      · exact absurd (sol_of_good hT y r d0 H G hg h1) h2
      · norm_num
      · exact le_refl _
    · rw [show ind (2 * r ≤ (cand hT y H).length) = 0 from if_neg hg, zero_mul]
      exact Finset.sum_nonneg fun G _ => ind_nonneg _
  have hsum := Finset.sum_le_sum fun H (_ : H ∈ Finset.univ) => hpt H
  rw [← Finset.sum_mul] at hsum
  have hH := H_good hT y r hl hμH hrH
  have hprod : (9 / 10 * ΩH) * (3 / 4 * ΩG) ≤
      (∑ H : Fin M → Fin N, ind (2 * r ≤ (cand hT y H).length)) * (3 / 4 * ΩG) :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  rw [Nat.cast_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hpos := mul_pos hΩH hΩG
  nlinarith [hsum, hprod]

/-- The algorithm as a `CAlg`. -/
noncomputable def algA : CAlg M N l N0 where
  σ := St M N N0 l r
  s0 := s0 r d0
  prog := fun y => progA hT y r d0
  wf := by
    intro y st hst
    cases st with
    | rand K => exact absurd (progA_query hT y r d0 _ hst) (by simp [CStep.isQuery])
    | qH _ _ => trivial
    | qG _ _ => trivial
  out := outA r d0

lemma algA_numQ (y : Fin N) : cNumQ ((algA (N0 := N0) hT r d0).prog y) = l * m + 2 * r := by
  show cNumQ (progA (N0 := N0) hT y r d0) = l * m + 2 * r
  unfold cNumQ
  rw [List.filter_eq_self.mpr (fun st hst => progA_query hT y r d0 st hst)]
  unfold progA ptsH
  simp

lemma algA_success (hl : 1 ≤ l) (hμH : 40 ≤ (m : ℝ) ^ l / N)
    (hrH : 2 * (r : ℝ) ≤ (m : ℝ) ^ l / N / 2) (hμG : 16 ≤ (r : ℝ) ^ 2 / N0)
    (D : Fin N → ℝ) (hD : IsDistribution D) :
    1 / 2 ≤ (algA (N0 := N0) hT r d0).success D := by
  unfold CAlg.success
  refine le_trans ?_ (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (succ_y hT y r d0 hl hμH hrH hμG) (hD.1 y))
  rw [← Finset.sum_mul, hD.2]
  norm_num

end Prob


/-! ### Parameter bounds -/

section Params

lemma X_pow {l : ℕ} (hl : 1 ≤ l) {N N0 : ℝ} (hN : 0 ≤ N) (hN0 : 0 ≤ N0) :
    (N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l))) ^ l = N * Real.sqrt N0 := by
  have hl0 : (l : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  rw [mul_pow, ← Real.rpow_natCast (N ^ _), ← Real.rpow_natCast (N0 ^ _), ← Real.rpow_mul hN,
    ← Real.rpow_mul hN0, Real.sqrt_eq_rpow]
  have e1 : (1 : ℝ) / l * l = 1 := by field_simp
  have e2 : (1 : ℝ) / (2 * l) * l = 1 / 2 := by field_simp
  rw [e1, e2, Real.rpow_one]

lemma one_le_X {l : ℕ} {N N0 : ℝ} (hN : 1 ≤ N) (hN0 : 1 ≤ N0) :
    1 ≤ N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l)) := by
  have h1 : 1 ≤ N ^ ((1 : ℝ) / l) := Real.one_le_rpow hN (by positivity)
  have h2 : 1 ≤ N0 ^ ((1 : ℝ) / (2 * l)) := Real.one_le_rpow hN0 (by positivity)
  nlinarith

lemma sqrt_le_KX (l : ℕ) (hl : 1 ≤ l) (c0 : ℝ) (hc0 : 0 < c0) (N N0 : ℝ) (hN : 1 ≤ N)
    (hN0 : 1 ≤ N0)
    (h : if l = 1 then N0 ≤ N ^ c0 else N0 ≤ c0 * N ^ ((2 : ℝ) / ((l : ℝ) - 1))) :
    Real.sqrt N0 ≤ max 1 c0 * (N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l))) := by
  set X := N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l)) with hXdef
  have hX : X ^ l = N * Real.sqrt N0 := X_pow hl (by linarith) (by linarith)
  have hs : 1 ≤ Real.sqrt N0 := Real.one_le_sqrt.mpr hN0
  have hK : 1 ≤ max 1 c0 := le_max_left _ _
  have hX1 : 1 ≤ X := one_le_X hN hN0
  by_cases hl1 : l = 1
  · subst hl1
    rw [pow_one] at hX
    rw [hX]
    nlinarith
  · have h' : N0 ≤ c0 * N ^ ((2 : ℝ) / ((l : ℝ) - 1)) := by rw [if_neg hl1] at h; exact h
    have hl2 : 2 ≤ l := by omega
    set K := max 1 c0 with hKdef
    have hcK : c0 ≤ K := le_max_right _ _
    have h2l : 2 * l ≠ 0 := by omega
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) h2l]
    have lhs : Real.sqrt N0 ^ (2 * l) = N0 ^ l := by
      rw [pow_mul, Real.sq_sqrt (by linarith)]
    have rhs : (K * X) ^ (2 * l) = K ^ (2 * l) * (N ^ 2 * N0) := by
      have e : X ^ (2 * l) = (X ^ l) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [mul_pow, e, hX, mul_pow, Real.sq_sqrt (by linarith)]
    rw [lhs, rhs]
    have hl1' : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hlpos : (0 : ℝ) < (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      linarith
    have hpow : (c0 * N ^ ((2 : ℝ) / ((l : ℝ) - 1))) ^ (l - 1) = c0 ^ (l - 1) * N ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (N ^ _), ← Real.rpow_mul (by linarith), hl1']
      have : (2 : ℝ) / ((l : ℝ) - 1) * ((l : ℝ) - 1) = 2 := by field_simp
      rw [this]
      norm_cast
    have h3 : N0 ^ (l - 1) ≤ c0 ^ (l - 1) * N ^ 2 := by
      rw [← hpow]
      exact pow_le_pow_left₀ (by linarith) h' _
    have h4 : c0 ^ (l - 1) ≤ K ^ (2 * l) := by
      calc c0 ^ (l - 1) ≤ K ^ (l - 1) := pow_le_pow_left₀ hc0.le hcK _
        _ ≤ K ^ (2 * l) := pow_le_pow_right₀ hK (by omega)
    have h5 : N0 ^ l = N0 ^ (l - 1) * N0 := by
      rw [← pow_succ]; congr 1; omega
    rw [h5]
    have hN2 : 0 ≤ N ^ 2 := by positivity
    have : N0 ^ (l - 1) ≤ K ^ (2 * l) * N ^ 2 := by nlinarith
    nlinarith

lemma X_le (l : ℕ) (hl : 1 ≤ l) (c0 : ℝ) (hc0 : 0 < c0) (N N0 : ℝ) (hN : 1 ≤ N)
    (hN0 : 1 ≤ N0)
    (h : if l = 1 then N0 ≤ N ^ c0 else N0 ≤ c0 * N ^ ((2 : ℝ) / ((l : ℝ) - 1))) :
    N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l)) ≤ max 1 c0 * N ^ (3 + c0) := by
  have hK : 1 ≤ max 1 c0 := le_max_left _ _
  have hcK : c0 ≤ max 1 c0 := le_max_right _ _
  have hNpos : 0 < N := by linarith
  have hA : N ^ ((1 : ℝ) / l) ≤ N := by
    calc N ^ ((1 : ℝ) / l) ≤ N ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN
          rw [div_le_one (by exact_mod_cast hl)]
          exact_mod_cast hl
      _ = N := Real.rpow_one N
  have hB : N0 ^ ((1 : ℝ) / (2 * l)) ≤ N0 := by
    calc N0 ^ ((1 : ℝ) / (2 * l)) ≤ N0 ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN0
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ l := by exact_mod_cast hl
          linarith
      _ = N0 := Real.rpow_one N0
  have hB0 : 0 ≤ N0 ^ ((1 : ℝ) / (2 * l)) := by positivity
  by_cases hl1 : l = 1
  · have h' : N0 ≤ N ^ c0 := by rw [if_pos hl1] at h; exact h
    have e : N ^ (3 + c0) = N ^ (2 : ℝ) * N * N ^ c0 := by
      rw [show (3 : ℝ) + c0 = 2 + 1 + c0 by ring, Real.rpow_add hNpos, Real.rpow_add hNpos,
        Real.rpow_one]
    rw [e]
    have hN2 : 1 ≤ N ^ (2 : ℝ) := Real.one_le_rpow hN (by norm_num)
    have hNc : 0 ≤ N ^ c0 := by positivity
    calc N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l)) ≤ N * N0 := by nlinarith
      _ ≤ N * N ^ c0 := by nlinarith
      _ ≤ 1 * (N ^ (2 : ℝ) * N * N ^ c0) := by
          have h0 := mul_nonneg hNpos.le hNc
          nlinarith [mul_le_mul_of_nonneg_right hN2 h0]
      _ ≤ max 1 c0 * (N ^ (2 : ℝ) * N * N ^ c0) := by
          apply mul_le_mul_of_nonneg_right hK; positivity
  · have h' : N0 ≤ c0 * N ^ ((2 : ℝ) / ((l : ℝ) - 1)) := by rw [if_neg hl1] at h; exact h
    have hl2 : 2 ≤ l := by omega
    have hlpos : (1 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl2
      linarith
    have hE : N ^ ((2 : ℝ) / ((l : ℝ) - 1)) ≤ N ^ (2 : ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hN
      rw [div_le_iff₀ (by linarith)]
      linarith
    have e : N ^ (3 + c0) = N ^ (2 : ℝ) * N * N ^ c0 := by
      rw [show (3 : ℝ) + c0 = 2 + 1 + c0 by ring, Real.rpow_add hNpos, Real.rpow_add hNpos,
        Real.rpow_one]
    rw [e]
    have hNc : 1 ≤ N ^ c0 := Real.one_le_rpow hN hc0.le
    have hN2 : 0 ≤ N ^ (2 : ℝ) := by positivity
    have h0 : N0 ≤ max 1 c0 * N ^ (2 : ℝ) := by
      calc N0 ≤ c0 * N ^ ((2 : ℝ) / ((l : ℝ) - 1)) := h'
        _ ≤ max 1 c0 * N ^ (2 : ℝ) := by
          apply mul_le_mul hcK hE (by positivity) (by linarith)
    calc N ^ ((1 : ℝ) / l) * N0 ^ ((1 : ℝ) / (2 * l)) ≤ N * N0 := by nlinarith
      _ ≤ N * (max 1 c0 * N ^ (2 : ℝ)) := by nlinarith
      _ = max 1 c0 * (N ^ (2 : ℝ) * N) := by ring
      _ ≤ max 1 c0 * (N ^ (2 : ℝ) * N * N ^ c0) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have h00 := mul_nonneg hN2 hNpos.le
          nlinarith [mul_le_mul_of_nonneg_left hNc h00]

end Params

end T64

open T64 in
theorem solution (l : ℕ) (hl : 1 ≤ l) (c0 : ℝ) (hc0 : 0 < c0) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ (N N0 M : ℕ) [NeZero N],
      Nstar ≤ N → (N : ℝ) ^ a ≤ M → 1 ≤ N0 →
      (if l = 1 then (N0 : ℝ) ≤ (N : ℝ) ^ c0
        else (N0 : ℝ) ≤ c0 * (N : ℝ) ^ ((2 : ℝ) / ((l : ℝ) - 1))) →
      ∀ D : Fin N → ℝ, IsDistribution D →
      ∃ A : CAlg M N l N0,
        A.QueriesBetween (C⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / l) * (N0 : ℝ) ^ ((1 : ℝ) / (2 * l))))
          (C * ((N : ℝ) ^ ((1 : ℝ) / l) * (N0 : ℝ) ^ ((1 : ℝ) / (2 * l)))) ∧
        p ≤ A.success D := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hK : 1 ≤ max 1 c0 := le_max_left _ _
  refine ⟨1 / 2, by norm_num, 41 * l + 16 * max 1 c0, by linarith, 4 + c0,
    ⌈41 * (l : ℝ) * max 1 c0⌉₊ + 1, ?_⟩
  intro N N0 M _ hNstar hM hN0 hcond D hD
  haveI : NeZero N0 := ⟨by omega⟩
  set K0 : ℝ := max 1 c0 with hK0
  set X : ℝ := (N : ℝ) ^ ((1 : ℝ) / l) * (N0 : ℝ) ^ ((1 : ℝ) / (2 * l)) with hXdef
  set m : ℕ := ⌈40 * X⌉₊ with hmdef
  set r : ℕ := 4 * (Nat.sqrt N0 + 1) with hrdef
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hN01 : (1 : ℝ) ≤ N0 := by exact_mod_cast hN0
  have hX1 : 1 ≤ X := one_le_X hN1 hN01
  have hm1 : 40 * X ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 40 * X + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs1 : 1 ≤ Real.sqrt N0 := Real.one_le_sqrt.mpr hN01
  have hsX : Real.sqrt N0 ≤ K0 * X := sqrt_le_KX l hl c0 hc0 N N0 hN1 hN01 hcond
  have hXle : X ≤ K0 * (N : ℝ) ^ (3 + c0) := X_le l hl c0 hc0 N N0 hN1 hN01 hcond
  have hlm : ((l * m : ℕ) : ℝ) ≤ 41 * l * X := by
    rw [Nat.cast_mul]; nlinarith
  -- `l * m ≤ M`
  have hT : l * m ≤ M := by
    have hNs : 41 * (l : ℝ) * K0 ≤ N := by
      have h1 : (⌈41 * (l : ℝ) * K0⌉₊ : ℝ) + 1 ≤ N := by exact_mod_cast hNstar
      have h2 : 41 * (l : ℝ) * K0 ≤ ⌈41 * (l : ℝ) * K0⌉₊ := Nat.le_ceil _
      linarith
    have hpow : (N : ℝ) ^ (4 + c0) = N * (N : ℝ) ^ (3 + c0) := by
      rw [show (4 : ℝ) + c0 = 1 + (3 + c0) by ring, Real.rpow_add hNpos, Real.rpow_one]
    have hP : 0 ≤ (N : ℝ) ^ (3 + c0) := by positivity
    have : ((l * m : ℕ) : ℝ) ≤ M := by
      calc ((l * m : ℕ) : ℝ) ≤ 41 * l * X := hlm
        _ ≤ 41 * l * (K0 * (N : ℝ) ^ (3 + c0)) := by
          apply mul_le_mul_of_nonneg_left hXle; positivity
        _ = (41 * l * K0) * (N : ℝ) ^ (3 + c0) := by ring
        _ ≤ N * (N : ℝ) ^ (3 + c0) := mul_le_mul_of_nonneg_right hNs hP
        _ = (N : ℝ) ^ (4 + c0) := hpow.symm
        _ ≤ M := hM
    exact_mod_cast this
  have hm0 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hMpos : 0 < M := by
    have : 1 ≤ l * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  let d0 : Tup M l := fun _ => ⟨0, hMpos⟩
  -- the algorithm
  refine ⟨algA hT r d0, ?_, ?_⟩
  · -- query count
    intro y
    rw [algA_numQ]
    have hsq : (Nat.sqrt N0 : ℝ) ≤ Real.sqrt N0 := Real.nat_sqrt_le_real_sqrt
    have hr : ((2 * r : ℕ) : ℝ) ≤ 16 * K0 * X := by
      rw [hrdef]; push_cast
      nlinarith
    have hC1 : 1 ≤ 41 * (l : ℝ) + 16 * K0 := by linarith
    constructor
    · have h1 : (41 * (l : ℝ) + 16 * K0)⁻¹ * X ≤ X := by
        have : (41 * (l : ℝ) + 16 * K0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC1
        nlinarith
      have h2 : X ≤ ((l * m + 2 * r : ℕ) : ℝ) := by
        push_cast
        have : (m : ℝ) ≤ l * m := by nlinarith
        have : (0 : ℝ) ≤ 2 * r := by positivity
        linarith
      linarith
    · have : ((l * m + 2 * r : ℕ) : ℝ) = ((l * m : ℕ) : ℝ) + ((2 * r : ℕ) : ℝ) := by push_cast; ring
      rw [this]
      nlinarith
  · -- success probability
    have hsq : (Nat.sqrt N0 : ℝ) ≤ Real.sqrt N0 := Real.nat_sqrt_le_real_sqrt
    have hXl : X ^ l = N * Real.sqrt N0 := X_pow hl (by linarith) (by linarith)
    have hml : (40 : ℝ) ^ l * (N * Real.sqrt N0) ≤ (m : ℝ) ^ l := by
      rw [← hXl, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hm1 l
    have h40 : (40 : ℝ) ≤ 40 ^ l := le_self_pow₀ (by norm_num) (by omega)
    have hNs : 0 ≤ (N : ℝ) * Real.sqrt N0 := by positivity
    have hml' : 40 * (N * Real.sqrt N0) ≤ (m : ℝ) ^ l := by nlinarith
    have hdiv : 40 * Real.sqrt N0 ≤ (m : ℝ) ^ l / N := by
      rw [le_div_iff₀ hNpos]; nlinarith
    have hμH : 40 ≤ (m : ℝ) ^ l / N := by nlinarith
    have hrH : 2 * (r : ℝ) ≤ (m : ℝ) ^ l / N / 2 := by
      rw [hrdef]; push_cast
      linarith
    have hμG : 16 ≤ (r : ℝ) ^ 2 / N0 := by
      have hlt : N0 < (Nat.sqrt N0 + 1) * (Nat.sqrt N0 + 1) := Nat.lt_succ_sqrt N0
      have hlt' : (N0 : ℝ) < ((Nat.sqrt N0 : ℝ) + 1) * ((Nat.sqrt N0 : ℝ) + 1) := by
        exact_mod_cast hlt
      rw [le_div_iff₀ (by linarith), hrdef]
      push_cast
      linarith
    exact algA_success hT r d0 hl hμH hrH hμG D hD
